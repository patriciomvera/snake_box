import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2474028 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (lf 1400875) (lf 6241755205) (lf 68727060930637)) (node (node (lf 139273) (lf 11274616839) (lf 139273) (lf 139273)) (lf 106114751766697) (lf 120960776315076) (lf 141303419347177)) (node (node (lf 972865490711117960) (lf 117657945423896) (lf 972865490711117960) (lf 972865490711117960)) (lf 1548349) (lf 16980353229) (lf 3416479)) (node (node (lf 2617548835) (lf 119860995244116) (lf 2617548835) (lf 2617548835)) (lf 13356277955) (lf 130307497435301) (lf 3547567))) (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (lf 3288703019) (lf 6376005711) (lf 139104396091597)) (node (node (lf 10403111059) (lf 15301640199) (lf 10403111059) (lf 10403111059)) (lf 33538661834773) (lf 118761685827734) (lf 679987)) (node (node (lf 2214830107) (lf 126455112319016) (lf 2214830107) (lf 2214830107)) (lf 139101174472891) (lf 14967038159) (lf 3211535)) (node (node (lf 55528894308389) (lf 128657491050586) (lf 55528894308389) (lf 55528894308389)) (lf 125908377182403) (lf 130857454854342) (lf 3211601))) (node (node (node (lf 79790579942186610048679940) (lf 11275378728) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906218149) (lf 1712209) (lf 7584210991)) (node (node (lf 117108525670547) (lf 12080021521) (lf 117108525670547) (lf 117108525670547)) (lf 4228177943) (lf 52233044189211) (lf 138554170359994)) (node (node (lf 14832345237) (lf 138550545711156) (lf 14832345237) (lf 14832345237)) (lf 4362592315) (lf 14832771233) (lf 3211553)) (node (node (lf 8412526040113556504708) (lf 136355548954736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 98531217821735768159698950) (lf 1080992019110461608) (lf 3490139))) (node (node (node (lf 253969) (lf 15301910628) (lf 253969) (lf 253969)) (lf 16040452267) (lf 6107586627) (lf 1080995317913600174)) (node (node (lf 118208171548823) (lf 15435874321) (lf 118208171548823) (lf 118208171548823)) (lf 8120606761) (lf 68725718605901) (lf 17249050873)) (node (node (lf 14966579355) (lf 125357211287616) (lf 14966579355) (lf 14966579355)) (lf 11806208975238779502624) (lf 6913024035) (lf 3391797)) (node (lf 2751782949) (lf 58829979607107) (lf 16040960235) (lf 3424615)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391859) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994520702001000833058) (lf 13758980293) (lf 110016382146554406048989228)) (node (node (lf 1187977) (lf 12482723847) (lf 1187977) (lf 1187977)) (lf 8855234388183685070992) (lf 990910679573102740) (lf 141303419347121)) (node (node (lf 50031738740763) (lf 128653061865496) (lf 50031738740763) (lf 50031738740763)) (lf 68723570860085) (lf 9298154428528259072156) (lf 3547567)) (node (node (lf 2886000675) (lf 131955623329876) (lf 2886000675) (lf 2886000675)) (lf 1613893) (lf 129757741613220) (lf 3162439))) (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (lf 3288703013) (lf 7449862223) (lf 9298240007368016167116)) (node (node (lf 46730922074131) (lf 15704342535) (lf 46730922074131) (lf 46730922074131)) (lf 11363464594523139899412) (lf 136903762043093) (lf 141303956185305)) (node (node (lf 4093878293) (lf 138549740404776) (lf 4093878293) (lf 4093878293)) (lf 106115557138589) (lf 1004422578034032798) (lf 3326223)) (node (node (lf 95119098552483) (lf 126459138850916) (lf 95119098552483) (lf 95119098552483)) (lf 1026937276495052932) (lf 130857387475110) (lf 3424597))) (node (node (node (lf 368657) (lf 12483338298) (lf 368657) (lf 368657)) (lf 4228259887) (lf 12396716465226540220432) (lf 7449927759)) (node (node (lf 117110136316053) (lf 12885426193) (lf 117110136316053) (lf 117110136316053)) (lf 434201) (lf 52232909905947) (lf 208915598770236)) (node (node (lf 2214846491) (lf 117660227125306) (lf 2214846491) (lf 2214846491)) (lf 516155) (lf 1153043565163249872) (lf 3195173)) (node (lf 6912532515) (lf 963883583311200390) (lf 1925227) (lf 3342685))) (node (node (node (lf 9961593105864873607174) (lf 15704563818) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8781505959783715651750) (lf 51132995624981) (lf 62129856946257)) (node (node (lf 963857191810515078) (lf 16107044881) (lf 963857191810515078) (lf 963857191810515078)) (lf 8120705049) (lf 12839352759550854397980) (lf 17249050817)) (node (node (lf 8191210140627843104918) (lf 136352327729216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 141300197728433) (lf 59930162520133) (lf 3408183)) (node (lf 97318121824421) (lf 120410282221763) (lf 62129722712165) (lf 3359083)))) (node (node (node (node (lf 1335443) (lf 3539315) (lf 1335443) (lf 1335443)) (lf 102815948431523) (lf 14832771277) (lf 139104127639781)) (node (node (lf 1812111379) (lf 589831) (lf 1812111379) (lf 1812111379)) (lf 3959857203) (lf 1540282755446358038) (lf 9445818464107210014928)) (node (node (lf 87421711769747) (lf 98967321215016) (lf 87421711769747) (lf 87421711769747)) (lf 68723839311917) (lf 6376087631) (lf 3227913)) (node (node (lf 11208532131) (lf 125358687682646) (lf 11208532131) (lf 11208532131)) (lf 46734412161093) (lf 1612349146651181126) (lf 3424585))) (node (node (node (lf 319495) (lf 3539325) (lf 319495) (lf 319495)) (lf 7315365933) (lf 16040730831) (lf 9298226494919463764140)) (node (node (lf 46731190542357) (lf 16643981319) (lf 46731190542357) (lf 46731190542357)) (lf 12148048020) (lf 136903762043033) (lf 16712007896)) (node (node (lf 10805813403) (lf 116560312827956) (lf 10805813403) (lf 10805813403)) (lf 139100905971885) (lf 14967054545) (lf 3277077)) (node (node (lf 125905692565667) (lf 138553766936676) (lf 125905692565667) (lf 125905692565667)) (lf 47833655337027) (lf 136905372803303) (lf 3359063))) (node (node (node (lf 9887797121271134814212) (lf 1089608) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4228243495) (lf 1080978823360118928) (lf 132507192090831)) (node (node (lf 7822230220957683957892) (lf 14227767313) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 991297) (lf 12765561280206010400794) (lf 1153060608667254972)) (node (node (lf 6375596055) (lf 128655343566906) (lf 6375596055) (lf 6375596055)) (lf 516127) (lf 1153043564894748832) (lf 3522857)) (node (lf 127004935774371) (lf 12101424440460528091144) (lf 59930565173323) (lf 3375461))) (node (node (node (lf 1302663) (lf 16644087928) (lf 1302663) (lf 1302663)) (lf 62125695672361) (lf 1531274456545771540) (lf 1657386792661942320)) (node (node (lf 88520954912905) (lf 16912449553) (lf 88520954912905) (lf 88520954912905)) (lf 34638710399003) (lf 16980353243) (lf 17248952513)) (node (node (lf 106113677910169) (lf 14630469704) (lf 106113677910169) (lf 106113677910169)) (lf 1153027620231151776) (lf 1603340847750594628) (lf 3391803)) (node (lf 128104447402121) (lf 981897982156300482) (lf 68726792478821) (lf 3342701)))) (node (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (lf 837765199746654370) (lf 15906611405) (lf 139104127639725)) (node (node (lf 5570256915) (lf 14362001415) (lf 5570256915) (lf 5570256915)) (lf 417811) (lf 122610110881991) (lf 9445818464106941382832)) (node (node (lf 120407194820755) (lf 116559507521576) (lf 120407194820755) (lf 120407194820755)) (lf 95507501207548606221221916) (lf 12913148743045081579550) (lf 3260685)) (node (node (lf 1351717) (lf 136353804124246) (lf 1351717) (lf 1351717)) (lf 97926090784102505085681668) (lf 13208364209366475784230) (lf 3195211))) (node (node (node (lf 1368199) (lf 1187845) (lf 1368199) (lf 1368199)) (lf 11879686309) (lf 14966972615) (lf 7584211051)) (node (node (lf 83418980732527781374738436) (lf 10200743953) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 516119) (lf 16711884953) (lf 2072763)) (node (node (lf 10805813397) (lf 126455917625396) (lf 10805813397) (lf 10805813397)) (lf 9298023808194401632412) (lf 17248805025) (lf 3162395)) (node (node (lf 125906229469349) (lf 138553901154406) (lf 125906229469349) (lf 125906229469349)) (lf 56630687899719) (lf 132506789388457) (lf 3490135))) (node (node (node (lf 1417373) (lf 14362386518) (lf 1417373) (lf 1417373)) (lf 12819243183) (lf 5704933395) (lf 131407411994831)) (node (node (lf 5838659603) (lf 14630469649) (lf 5838659603) (lf 5838659603)) (lf 4362510377) (lf 1810525) (lf 770110)) (node (node (lf 12819112095) (lf 12885491776) (lf 12819112095) (lf 12819112095)) (lf 105565935583390) (lf 6778806339) (lf 3309867)) (node (lf 8486285992611741450374) (lf 1477224663142137864) (lf 13355938164705535475754) (lf 3506533))) (node (node (node (lf 1695903) (lf 1105937) (lf 1695903) (lf 1695903)) (lf 91882494649641645356941328) (lf 121510599237829) (lf 141303419363561)) (node (node (lf 7969714099905612644488) (lf 102264782405656) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11584834534455803985946) (lf 121510733455517) (lf 3195139)) (node (node (lf 10805813401) (lf 16107044936) (lf 10805813401) (lf 10805813401)) (lf 1597507) (lf 1603340847750348836) (lf 3277117)) (node (lf 8560081976655523119240) (lf 6241755211) (lf 68726792478765) (lf 3375473))))) (node (node (node (node (node (lf 286739) (lf 3506545) (lf 286739) (lf 286739)) (lf 58827831877675) (lf 7315497029) (lf 68727060930605)) (node (node (lf 270353) (lf 11275395112) (lf 270353) (lf 270353)) (lf 132503030833321) (lf 120960776315028) (lf 132507057856721)) (node (node (lf 1269787) (lf 119856968712216) (lf 1269787) (lf 1269787)) (lf 35738222026805) (lf 16980353181) (lf 3449251)) (node (node (lf 2885984291) (lf 125358553464916) (lf 2885984291) (lf 2885984291)) (lf 13624713411) (lf 129757943210180) (lf 3457347))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (lf 3020251173) (lf 7449731147) (lf 139104396091565)) (node (node (lf 1220629) (lf 15301927012) (lf 1220629) (lf 1220629)) (lf 29140480991253) (lf 999917878962077846) (lf 203416228479026)) (node (node (lf 1946378261) (lf 128654135607336) (lf 1946378261) (lf 1946378261)) (lf 103916399665325) (lf 14967038111) (lf 3244303)) (node (node (lf 55528894341157) (lf 131956025983066) (lf 55528894341157) (lf 55528894341157)) (lf 125908377247941) (lf 130857454854310) (lf 3342673))) (node (node (node (lf 684626317392527492) (lf 12080021509) (lf 684626317392527492) (lf 684626317392527492)) (lf 15906349229) (lf 62127843434569) (lf 7449960551)) (node (node (lf 117110136283283) (lf 12080783412) (lf 117110136283283) (lf 117110136283283)) (lf 1396149972701069334) (lf 51133398278219) (lf 2072701)) (node (node (lf 14832607389) (lf 105565599039546) (lf 14832607389) (lf 14832607389)) (lf 532543) (lf 17248788641) (lf 3277089)) (node (node (lf 1368103) (lf 138554572243056) (lf 1368103) (lf 1368103)) (lf 127007486173379) (lf 1117020816129425576) (lf 3178845))) (node (node (node (lf 385041) (lf 15435874309) (lf 385041) (lf 385041)) (lf 12819226791) (lf 6107586579) (lf 1080995317645164718)) (node (node (lf 118208171532435) (lf 15436226662) (lf 118208171532435) (lf 118208171532435)) (lf 8120606745) (lf 68725718605853) (lf 141304224751809)) (node (node (lf 12819095703) (lf 126456722931776) (lf 12819095703) (lf 12819095703)) (lf 106115691421857) (lf 7181459523) (lf 3424565)) (node (lf 2751782921) (lf 12175256455500821782594) (lf 15906726059) (lf 3457383)))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (lf 10994736874783114616866) (lf 14832738507) (lf 132507057873125)) (node (node (lf 1319057) (lf 12483354682) (lf 1319057) (lf 1319057)) (lf 8855301943827497320592) (lf 1761367) (lf 141303419314385)) (node (node (lf 50031738707987) (lf 131951596797976) (lf 50031738707987) (lf 50031738707987)) (lf 68723570860077) (lf 1826911) (lf 3383707)) (node (node (lf 3422871587) (lf 136353669906516) (lf 3422871587) (lf 3422871587)) (lf 46734143692867) (lf 1062977070777794724) (lf 3211591))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 14027448523) (lf 9298240007368016167084)) (node (node (lf 29139004465171) (lf 15704580202) (lf 29139004465171) (lf 29139004465171)) (lf 103915996881045) (lf 119311441764505) (lf 140754200363224)) (node (node (lf 6241361941) (lf 102266661453876) (lf 6241361941) (lf 6241361941)) (lf 139101174472885) (lf 14967087321) (lf 3490067)) (node (node (lf 99517145063587) (lf 128658162139236) (lf 99517145063587) (lf 99517145063587)) (lf 8412670172895966150788) (lf 132506789404901) (lf 3473749))) (node (node (node (lf 630801) (lf 12885426181) (lf 630801) (lf 630801)) (lf 3154468903) (lf 14027448525) (lf 7449927727)) (node (node (lf 117110136348821) (lf 12886089792) (lf 117110136348821) (lf 117110136348821)) (lf 991285) (lf 12765570287955625001034) (lf 208915598639164)) (node (node (lf 4228112411) (lf 119859250413626) (lf 4228112411) (lf 4228112411)) (lf 4228341807) (lf 999920078052524192) (lf 3227941)) (node (lf 6912598055) (lf 1035941177349128326) (lf 61030211084387) (lf 3318163))) (node (node (node (lf 1302673) (lf 16107044869) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 46734814781461) (lf 1657386792662171728)) (node (node (lf 1253401) (lf 16107315312) (lf 1253401) (lf 1253401)) (lf 8120508441) (lf 12839492372788972978204) (lf 17249018097)) (node (node (lf 1318945) (lf 138551351017536) (lf 1318945) (lf 1318945)) (lf 141300197728417) (lf 59930162520101) (lf 3424567)) (node (lf 92919941079177) (lf 129206375243971) (lf 68727060930667) (lf 3391851)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (lf 129204227498147) (lf 15906513101) (lf 130307900350669)) (node (node (lf 3422724115) (lf 1105992) (lf 3422724115) (lf 3422724115)) (lf 3557187619) (lf 1540278906820018198) (lf 9445818464107210014896)) (node (node (lf 120407194837147) (lf 102265856147496) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311901) (lf 6376087583) (lf 3178765)) (node (node (lf 11476967587) (lf 126458199326806) (lf 11476967587) (lf 11476967587)) (lf 55530505183301) (lf 1612349146651181094) (lf 3457353))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (lf 11879686315) (lf 13893198023) (lf 9298240007367613317292)) (node (node (lf 46732801155093) (lf 16644104312) (lf 46732801155093) (lf 46732801155093)) (lf 103366241058964) (lf 16711885013) (lf 140754200363224)) (node (node (lf 10537361557) (lf 117659824472116) (lf 10537361557) (lf 10537361557)) (lf 139100905971869) (lf 17248805081) (lf 3227927)) (node (node (lf 125906229436579) (lf 128658296356966) (lf 125906229436579) (lf 125906229436579)) (lf 56629748359235) (lf 132506789404841) (lf 3408215))) (node (node (node (lf 1286289) (lf 14227767301) (lf 1286289) (lf 1286289)) (lf 7449600047) (lf 5839167571) (lf 132507192090799)) (node (node (lf 1237015) (lf 14228267092) (lf 1237015) (lf 1237015)) (lf 335897) (lf 14967087323) (lf 7449862207)) (node (node (lf 6375858207) (lf 131953878499386) (lf 6375858207) (lf 6375858207)) (lf 106115691405487) (lf 1153042465383121056) (lf 3162411)) (node (lf 127005338443943) (lf 12101424440460528091144) (lf 59930565173291) (lf 3391845))) (node (node (node (lf 1433735) (lf 16912449541) (lf 1433735) (lf 1433735)) (lf 62126769446957) (lf 1531270608053633044) (lf 1657386792527724592)) (node (node (lf 119307817394325) (lf 16912621692) (lf 119307817394325) (lf 119307817394325)) (lf 34638576115755) (lf 14832853149) (lf 1157563659344281792)) (node (node (lf 10805829785) (lf 15301640264) (lf 10805829785) (lf 10805829785)) (lf 9445602264933595480224) (lf 1603340847750594596) (lf 3440955)) (node (lf 128104984289445) (lf 1053955576194228418) (lf 59930565189709) (lf 3285391)))) (node (node (node (node (lf 73733) (lf 3449251) (lf 73733) (lf 73733)) (lf 1053944579064430763) (lf 8707854109071898132676) (lf 139104396091621)) (node (node (lf 82814444134824463330082835) (lf 14362402902) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959840803) (lf 122609976533143) (lf 9445818463007429755056)) (node (node (lf 837756402579759250) (lf 117659019165736) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557187765) (lf 14967070935) (lf 3293453)) (node (node (lf 55528088969251) (lf 138552827412566) (lf 55528088969251) (lf 55528088969251)) (lf 97926681079912863791333380) (lf 131407277777095) (lf 3244363))) (node (node (node (lf 1630343) (lf 1089553) (lf 1630343) (lf 1630343)) (lf 12685025453) (lf 16040714439) (lf 7584211047)) (node (node (lf 99516071190675) (lf 10201735192) (lf 99516071190675) (lf 99516071190675)) (lf 319511) (lf 1117012018962530456) (lf 1925339)) (node (node (lf 12684894365) (lf 128654940913716) (lf 12684894365) (lf 12684894365)) (lf 9298010295745849426076) (lf 14832836817) (lf 3244315)) (node (node (lf 125906229502117) (lf 131957099724906) (lf 125906229502117) (lf 125906229502117)) (lf 56630687883331) (lf 136904835899561) (lf 3359067))) (node (node (node (lf 1679517) (lf 14630469637) (lf 1679517) (lf 1679517)) (lf 16040468655) (lf 6107619411) (lf 131407411994799)) (node (node (lf 5838725143) (lf 14630920282) (lf 5838725143) (lf 5838725143)) (lf 4362510361) (lf 51133398294605) (lf 7382745150)) (node (node (lf 14966595743) (lf 116561118134336) (lf 14966595743) (lf 14966595743)) (lf 105015844126878) (lf 6778806307) (lf 3178801)) (node (lf 1035923583082487942) (lf 1663051) (lf 13355938164705535279146) (lf 3539301))) (node (node (node (lf 1695919) (lf 1187975) (lf 1695919) (lf 1695919)) (lf 106114751783081) (lf 121510599237781) (lf 132507192074449)) (node (node (lf 972865490711134356) (lf 105563317338136) (lf 972865490711134356) (lf 972865490711134356)) (lf 11584825526706189451290) (lf 14832804045) (lf 3219847)) (node (node (lf 12953329821) (lf 16643981384) (lf 12953329821) (lf 12953329821)) (lf 4765294659) (lf 130307766132933) (lf 3309885)) (node (lf 1044928033423917192) (lf 7315497035) (lf 68727060930661) (lf 3408241))))) (node (node (node (node (node (lf 548883) (lf 3539313) (lf 548883) (lf 548883)) (lf 58827831894059) (lf 7315628109) (lf 68726792429645)) (node (node (lf 401425) (lf 12080021511) (lf 401425) (lf 401425)) (lf 132504104607917) (lf 118761551593620) (lf 132507057856689)) (node (node (lf 50029725442067) (lf 125354526933016) (lf 50029725442067) (lf 50029725442067)) (lf 68723839311931) (lf 139103053717709) (lf 3482023)) (node (node (lf 3422855203) (lf 126458065109076) (lf 3422855203) (lf 3422855203)) (lf 13624729795) (lf 129757943210148) (lf 3195205))) (node (node (node (lf 1220741) (lf 3375485) (lf 1220741) (lf 1220741)) (lf 4094009387) (lf 6375989319) (lf 139104127590605)) (node (node (lf 15944596496403) (lf 15435874311) (lf 15944596496403) (lf 15944596496403)) (lf 4094074917) (lf 122060220711062) (lf 2039929)) (node (node (lf 4093878299) (lf 131952670539816) (lf 4093878299) (lf 4093878299)) (lf 103916399665309) (lf 122610245099727) (lf 3260687)) (node (node (lf 88253503491431971867082756) (lf 136354072559706) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 954875284410613892) (lf 1071984270166769830) (lf 3375445))) (node (node (node (lf 756683911430455428) (lf 12080685108) (lf 756683911430455428) (lf 756683911430455428)) (lf 8707709976289488486564) (lf 62127843418185) (lf 7449960527)) (node (node (lf 99516339658901) (lf 12482723857) (lf 99516339658901) (lf 99516339658901)) (lf 532533) (lf 51133398278171) (lf 68726792364093)) (node (node (lf 8117414157133615939732) (lf 12482838586) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362592303) (lf 14564335777) (lf 3424547)) (node (node (lf 56627600613411) (lf 138555109113976) (lf 56627600613411) (lf 56627600613411)) (lf 127008023044291) (lf 1117024664621465768) (lf 3195229))) (node (node (node (lf 647185) (lf 15436128358) (lf 647185) (lf 647185)) (lf 16040452263) (lf 1744981) (lf 1076488969238724782)) (node (node (lf 711652314142883974) (lf 15704342545) (lf 711652314142883974) (lf 711652314142883974)) (lf 4362412057) (lf 68725718556749) (lf 17249050865)) (node (node (lf 14966579351) (lf 128655746220096) (lf 14966579351) (lf 14966579351)) (lf 141300197744829) (lf 7181459491) (lf 3522869)) (node (lf 2751766537) (lf 12175328513094859710530) (lf 1071986469458493610) (lf 3506535)))) (node (node (node (node (lf 1335431) (lf 3473779) (lf 1335431) (lf 1335431)) (lf 96218878664867) (lf 15906480331) (lf 132507057873101)) (node (node (lf 1450129) (lf 12885426183) (lf 1450129) (lf 1450129)) (lf 8855301943827363070096) (lf 52232641470535) (lf 141303419314353)) (node (node (lf 10404224882845128286226) (lf 136349643374616) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570860061) (lf 6376087639) (lf 3178761)) (node (node (lf 6644129827) (lf 138552693194836) (lf 6644129827) (lf 6644129827)) (lf 55530236715075) (lf 1892455) (lf 3375433))) (node (node (node (lf 73735) (lf 3473789) (lf 73735) (lf 73735)) (lf 4094009381) (lf 14027448519) (lf 8855504637150434525356)) (node (node (lf 46731190509587) (lf 16107044871) (lf 46731190509587) (lf 46731190509587)) (lf 12617949348) (lf 16711885015) (lf 17181909224)) (node (node (lf 6241624093) (lf 105565196386356) (lf 6241624093) (lf 6241624093)) (lf 139101174472877) (lf 14967087313) (lf 3178773)) (node (node (lf 125905424130211) (lf 131956697071716) (lf 125905424130211) (lf 125905424130211)) (lf 1026937276964839556) (lf 136904835916005) (lf 3490133))) (node (node (node (lf 368669) (lf 12885991488) (lf 368669) (lf 368669)) (lf 4228243499) (lf 16174948559) (lf 110620845065368920025317422)) (node (node (lf 6641530511650192507012) (lf 589841) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 532521) (lf 12765570287955625000986) (lf 1711436585126035516)) (node (node (lf 6375596059) (lf 125356808634426) (lf 6375596059) (lf 6375596059)) (lf 4228341791) (lf 1153043565163249824) (lf 3309861)) (node (lf 88859811084653856798556166) (lf 44535120453701) (lf 61030211084363) (lf 3342687))) (node (node (node (lf 1433745) (lf 16107217008) (lf 1433745) (lf 1433745)) (lf 35737416622121) (lf 51132995510293) (lf 1657386792662171696)) (node (node (lf 10330320810210796666888) (lf 16643981329) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1531963) (lf 14832853205) (lf 141303956250817)) (node (node (lf 35736342732825) (lf 14227767368) (lf 35736342732825) (lf 35736342732825)) (lf 869299194305052832) (lf 55531981545509) (lf 3522871)) (node (lf 128104447402149) (lf 129207314784459) (lf 62129722712141) (lf 3441003)))) (node (node (node (node (lf 1597603) (lf 3375481) (lf 1597603) (lf 1597603)) (lf 102816082649251) (lf 14832738501) (lf 130307900350637)) (node (node (lf 5570207763) (lf 14227767303) (lf 5570207763) (lf 5570207763)) (lf 483379) (lf 1540282755446259734) (lf 8892402629997261095088)) (node (node (lf 120407060603027) (lf 105564391079976) (lf 120407060603027) (lf 120407060603027)) (lf 68723570810925) (lf 6376054863) (lf 3195149)) (node (node (lf 11476983971) (lf 128657222615126) (lf 11476983971) (lf 11476983971)) (lf 55531042054213) (lf 1612345298024710182) (lf 3490121))) (node (node (node (lf 1122439) (lf 1105925) (lf 1122439) (lf 1122439)) (lf 11611234469) (lf 14966972619) (lf 1957999)) (node (node (lf 46732801187861) (lf 16912449543) (lf 46732801187861) (lf 46732801187861)) (lf 103366241058964) (lf 14564368537) (lf 2072811)) (node (node (lf 12684861595) (lf 119858847760436) (lf 12684861595) (lf 12684861595)) (lf 9298023808194401697964) (lf 14967054497) (lf 3490073)) (node (node (lf 99517413531813) (lf 131956831289446) (lf 99517413531813) (lf 99517413531813)) (lf 47834058006599) (lf 136904835915945) (lf 3424599))) (node (node (node (lf 1417361) (lf 14228168788) (lf 1417361) (lf 1417361)) (lf 11879702699) (lf 6107603027) (lf 132507192058063)) (node (node (lf 47830836387863) (lf 14362001425) (lf 47830836387863) (lf 47830836387863)) (lf 991273) (lf 14832853195) (lf 901214)) (node (node (lf 10805829787) (lf 136351925076026) (lf 10805829787) (lf 10805829787)) (lf 106115691405471) (lf 6913040483) (lf 3195179)) (node (lf 127005338427555) (lf 1477220814650114056) (lf 61030076801067) (lf 3424613))) (node (node (node (lf 1695879) (lf 16912523388) (lf 1695879) (lf 1695879)) (lf 62126769446953) (lf 12544200348022960848916) (lf 141303419363565)) (node (node (lf 119307280490633) (lf 92369177608216) (lf 119307280490633) (lf 119307280490633)) (lf 11584834534455804051498) (lf 121510733455565) (lf 3162371)) (node (node (lf 12953329823) (lf 15435874376) (lf 12953329823) (lf 12953329823)) (lf 1153027620231053472) (lf 1603336999258325028) (lf 3506491)) (node (lf 792726454291169416) (lf 1679437) (lf 59930565189677) (lf 3309935)))) (node (node (node (node (lf 172037) (lf 3473785) (lf 172037) (lf 172037)) (lf 1053944579064422562) (lf 1695823) (lf 132507057823949)) (node (node (lf 10134659219) (lf 14630469639) (lf 10134659219) (lf 10134659219)) (lf 3959840787) (lf 122060287959238) (lf 811091)) (node (node (lf 981871590655615122) (lf 119858042454056) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557187757) (lf 14967070927) (lf 3326221)) (node (node (lf 55528894275619) (lf 125358956118106) (lf 55528894275619) (lf 55528894275619)) (lf 117111747289283) (lf 131407277777063) (lf 3342667))) (node (node (node (lf 1122313) (lf 10201636888) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 16040845519) (lf 62129856897071)) (node (node (lf 117108257235091) (lf 11274616849) (lf 117108257235091) (lf 117108257235091)) (lf 4228276263) (lf 1794139) (lf 1925307)) (node (node (lf 14832378013) (lf 131953475846196) (lf 14832378013) (lf 14832378013)) (lf 1564735) (lf 17248788697) (lf 3277083)) (node (node (lf 6641602578041397330052) (lf 136355146301546) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 56630687948871) (lf 136905372803241) (lf 3391835))) (node (node (node (lf 1679533) (lf 14630821978) (lf 1679533) (lf 1679533)) (lf 11745452199) (lf 5839151171) (lf 1080995317913796814)) (node (node (lf 84023517438318590189256710) (lf 15301640209) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8120705077) (lf 68725718605909) (lf 7382745150)) (node (node (lf 10671579287) (lf 117660629778496) (lf 10671579287) (lf 10671579287)) (lf 1581121) (lf 7181492323) (lf 3211569)) (node (lf 1035923583015338118) (lf 58829979623499) (lf 13355929156955920744490) (lf 3359079))) (node (node (node (lf 927837191354318982) (lf 10200743943) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849705) (lf 119311307415701) (lf 141303419363505)) (node (node (lf 972861642219094152) (lf 10201137176) (lf 972861642219094152) (lf 972861642219094152)) (lf 11584834533905444192282) (lf 16980353237) (lf 3227907)) (node (node (lf 12953329817) (lf 16912449608) (lf 12953329817) (lf 12953329817)) (lf 5033730115) (lf 130307766132901) (lf 3350935)) (node (lf 1044931881915957384) (lf 5436448837) (lf 62129722662989) (lf 3441009))))) (node (node (node (node (node (lf 548899) (lf 3359091) (lf 548899) (lf 548899)) (lf 58827831861283) (lf 14027432139) (lf 68726792429613)) (node (node (lf 663569) (lf 12080701492) (lf 663569) (lf 663569)) (lf 132504104607913) (lf 120960574849172) (lf 141303419347153)) (node (node (lf 50031738724379) (lf 126454038577176) (lf 50031738724379) (lf 50031738724379)) (lf 33539064504349) (lf 139103053717661) (lf 3514795)) (node (node (lf 6644080675) (lf 128657088397396) (lf 6644080675) (lf 6644080675)) (lf 111063963566275) (lf 127558718357668) (lf 3342661))) (node (node (node (lf 1351813) (lf 3391869) (lf 1351813) (lf 1351813)) (lf 7315234859) (lf 7449731143) (lf 139104127590573)) (node (node (lf 29138736029715) (lf 15436144742) (lf 29138736029715) (lf 29138736029715)) (lf 33538661720085) (lf 14564384981) (lf 3080313)) (node (node (lf 6241361947) (lf 136350717116456) (lf 6241361947) (lf 6241361947)) (lf 106115557138605) (lf 122610245099679) (lf 3293455)) (node (node (lf 88255274378863047984037892) (lf 138553095848026) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1026932878448541828) (lf 127558852591782) (lf 3391829))) (node (node (node (lf 237585) (lf 12482723845) (lf 237585) (lf 237585)) (lf 1433647) (lf 12396576851988690042896) (lf 7449960495)) (node (node (lf 117108525703317) (lf 12483436602) (lf 117108525703317) (lf 117108525703317)) (lf 434217) (lf 52232909905995) (lf 208915598770268)) (node (node (lf 1302559) (lf 116560715481146) (lf 1302559) (lf 1302559)) (lf 4362592287) (lf 17248755873) (lf 3178789)) (node (lf 6912548903) (lf 127008023109831) (lf 1117024664621449384) (lf 3277149))) (node (node (node (lf 385055) (lf 15704342533) (lf 385055) (lf 385055)) (lf 16040583343) (lf 51132995625029) (lf 1974385)) (node (node (lf 963857191877664902) (lf 15704662122) (lf 963857191877664902) (lf 963857191877664902)) (lf 8120705065) (lf 68725718556701) (lf 141304224686273)) (node (node (lf 14966841503) (lf 131954281152576) (lf 14966841503) (lf 14966841503)) (lf 106115691323553) (lf 1876069) (lf 3359031)) (node (lf 10920688686960707141640) (lf 12175328519692063703115) (lf 1941613) (lf 3539303)))) (node (node (node (node (lf 1597575) (lf 3506547) (lf 1597575) (lf 1597575)) (lf 102816082665643) (lf 14027432133) (lf 132507057873069)) (node (node (lf 1712273) (lf 12886007872) (lf 1712273) (lf 1712273)) (lf 434227) (lf 1540282755446358086) (lf 132506789224625)) (node (node (lf 10404368998033204142098) (lf 138548666662936) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723839311925) (lf 52232909938719) (lf 3211529)) (node (node (lf 87650737709102135901454371) (lf 119861129461846) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 55531042021443) (lf 61029808365607) (lf 3408201))) (node (node (node (lf 188423) (lf 3506557) (lf 188423) (lf 188423)) (lf 7315234853) (lf 14966989007) (lf 9298240007368015970476)) (node (node (lf 46732801122323) (lf 16107233392) (lf 46732801122323) (lf 46732801122323)) (lf 12617949332) (lf 14564384921) (lf 17181909208)) (node (node (lf 85837127663781805736280084) (lf 12080185396) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139101174472861) (lf 17248805085) (lf 3227925)) (node (node (lf 99517413499043) (lf 136354743648356) (lf 99517413499043) (lf 99517413499043)) (lf 1630279) (lf 128108608659625) (lf 3539285))) (node (node (node (lf 630829) (lf 589829) (lf 630829) (lf 630829)) (lf 7449468971) (lf 16174948557) (lf 132507192090855)) (node (node (lf 7822122132367603810436) (lf 1187912) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 532505) (lf 12765570287955624935450) (lf 17249050845)) (node (node (lf 4228112407) (lf 126456320278586) (lf 4228112407) (lf 4228112407)) (lf 516143) (lf 1153043565163184288) (lf 3227943)) (node (lf 96218610196643) (lf 1477224663142154308) (lf 61030211084331) (lf 3514795))) (node (node (node (lf 1695889) (lf 16643981317) (lf 1695889) (lf 1695889)) (lf 62126769446959) (lf 1531274456545771588) (lf 13577312605488510795824)) (node (node (lf 119307280507017) (lf 16644186232) (lf 119307280507017) (lf 119307280507017)) (lf 34638710399019) (lf 14832853197) (lf 17249018049)) (node (node (lf 10625473221738958618640) (lf 14362001480) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1153027620231151792) (lf 59930162274341) (lf 3359035)) (node (lf 128104984289447) (lf 129207314768067) (lf 62129722712109) (lf 3457387)))) (node (node (node (node (lf 873787397950718084) (lf 3408249) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204361715875) (lf 15906480325) (lf 139104127639757)) (node (node (lf 3422773267) (lf 14228185172) (lf 3422773267) (lf 3422773267)) (lf 417827) (lf 12617996332616565440534) (lf 9445818464107209818288)) (node (node (lf 102815008776339) (lf 11274879016) (lf 102815008776339) (lf 102815008776339)) (lf 68723570810909) (lf 6376054815) (lf 3244301)) (node (node (lf 93469629776035) (lf 131955757547606) (lf 93469629776035) (lf 93469629776035)) (lf 55531042086981) (lf 1612349146650951718) (lf 3539273))) (node (node (node (lf 1237127) (lf 1089543) (lf 1237127) (lf 1237127)) (lf 12684992683) (lf 16040714443) (lf 62129856929895)) (node (node (lf 83417800140907063963435012) (lf 16912539772) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 516135) (lf 136903762026649) (lf 2072795)) (node (node (lf 14832345243) (lf 125356405981236) (lf 14832345243) (lf 14832345243)) (lf 9298023808194401697948) (lf 14966988961) (lf 3522841)) (node (node (lf 125905692598437) (lf 136354877866086) (lf 125905692598437) (lf 125905692598437)) (lf 56630151028807) (lf 136905372803301) (lf 3473751))) (node (node (node (lf 1679505) (lf 14362001413) (lf 1679505) (lf 1679505)) (lf 11879702695) (lf 5704933443) (lf 132507192058031)) (node (node (lf 5838675991) (lf 14362484822) (lf 5838675991) (lf 5838675991)) (lf 991257) (lf 999920078253801626) (lf 901182)) (node (node (lf 10805829783) (lf 138550948364346) (lf 10805829783) (lf 10805829783)) (lf 105565935583406) (lf 7181475939) (lf 3244331)) (node (lf 783718705347707014) (lf 1477224663142154248) (lf 13355938164705535475786) (lf 3457381))) (node (node (node (lf 1433759) (lf 1187847) (lf 1433759) (lf 1433759)) (lf 91880723694654925561987088) (lf 1531274456545656852) (lf 132507192107217)) (node (node (lf 720660063086346376) (lf 98966247473176) (lf 720660063086346376) (lf 720660063086346376)) (lf 11584834534455804051482) (lf 139103053766869) (lf 3187075)) (node (node (lf 106113677893785) (lf 15704342600) (lf 106113677893785) (lf 106113677893785)) (lf 1153027620096835744) (lf 13134568224772871192612) (lf 3522875)) (node (lf 1044931881915957412) (lf 5167996997) (lf 68726792478797) (lf 3342703)))) (node (node (node (node (lf 303109) (lf 3506553) (lf 303109) (lf 303109)) (lf 1417261) (lf 5436465223) (lf 132507057823917)) (node (node (lf 10403094675) (lf 14630838362) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 122060287959190) (lf 811059)) (node (node (lf 1286173) (lf 125355600674856) (lf 1286173) (lf 1286173)) (lf 106115557187741) (lf 14967070879) (lf 3162383)) (node (node (lf 55528357437477) (lf 126458467762266) (lf 55528357437477) (lf 55528357437477)) (lf 125907840311491) (lf 128108608413863) (lf 3178833))) (node (node (node (lf 40134926082057) (lf 11274616837) (lf 40134926082057) (lf 40134926082057)) (lf 12684992677) (lf 8781650092566125297862) (lf 7584211023)) (node (node (lf 99516339626131) (lf 11275477032) (lf 99516339626131) (lf 99516339626131)) (lf 4228276247) (lf 52233044189259) (lf 1794235)) (node (node (lf 12684861589) (lf 136351522422836) (lf 12684861589) (lf 12684861589)) (lf 4362592315) (lf 14832836769) (lf 3490077)) (node (node (lf 8412490009117514285188) (lf 138554169589866) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 98530627489893313900199942) (lf 1117024664621465828) (lf 3440987))) (node (node (node (lf 918828892453732484) (lf 15301640197) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819226795) (lf 5839151123) (lf 1080995317913796782)) (node (node (lf 118207768879251) (lf 15302008932) (lf 118207768879251) (lf 118207768879251)) (lf 3557105689) (lf 51133398294557) (lf 141304224751857)) (node (node (lf 12819095707) (lf 119859653066816) (lf 12819095707) (lf 12819095707)) (lf 35738356260913) (lf 6913024067) (lf 3309873)) (node (lf 1384489) (lf 58829979639883) (lf 13355938164155175485482) (lf 3408231))) (node (node (node (lf 1187857) (lf 10201653272) (lf 1187857) (lf 1187857)) (lf 132504104607919) (lf 121510330671253) (lf 132507191877809)) (node (node (lf 972865490711134344) (lf 116558433779736) (lf 972865490711134344) (lf 972865490711134344)) (lf 855787295844155546) (lf 14832803997) (lf 3350935)) (node (node (lf 7084274890716363292816) (lf 117661971955796) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 97322144410151951708749891) (lf 128108474179749) (lf 3522881)) (node (lf 1044931881915941000) (lf 6241787981) (lf 62129722662957) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p2474028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ca202ac8e70d5215bc2ab808f011623cc2f885730fa21f5438587030fba20ac02a88eb0c721b54363850b09b2153a02ac055119d2cde229846e95af2b5c5054ae188a611c202ac05700aa159c31888e70aae023c0468ae10d2e16c431a8aa711c52cd656b8572965f18e4595c3410dad2b3e31c86d48eff2a6c465470995f60e5451a47018e121dfa2b7c8e70aae06642b787010fbe2b3c4778b2f11962cac45f84b905ca22ea599c4ad11ad2cc64e88b20965f239c0cc85570ade1c043ef8acf11de2cac45f81a111862a8c377808d011601b4035835b06e92cb631c8afe9657023404481f503fe070c2de85b511d6278c47149d193a21f52567cacf0add2c461c985708fa70e341d883d48adf1f4c58888ef0ade22fc0cc81a111862c5417588ba9653153c592c6b70a512c5606482b08fa71f4c2b788bf0342230c3d3819911a62c5459247d38fa6235a58dc6e50da12c160e385948fa71f4c4738557160a23cc2f884a7119e2bec4694b058ade22fc3e987a711ce129c0d088c30332155c4698b2316362c144754b278aae17cc1cb85709637023c04586e5119e0e5423b847309b211542a7851b11b52c463e988e70aae2c442b885e70be217a44798b1b11d52c9622984731647028c1584b218be21b2258fc877107201fc05480b113c12c6e047808d00de01b436f869b0d2e16c43324b07852a1a8a2b7c199011a022458388e30ade23bc2da81fe8adf2c1c47187d30332239c04680890ade2c6c0ff4b1d8aae17a42b84b1b8aae16cc2b885e911d515be2b788e68df3208c37c49e593ca01a22b7c56f0fa6155c4678afb11a62c6625a8b1785ae22ea58ac395119d2c1e4738557160e23ac2f486370fa6066404680890ae22c4447786a7102a1c2c3ee85931627070c0fa4b11919e0e5425988d2961f177c2ec83fb07c52c2e3218abe960f06644738557011a022458388ef03ea070c5858593161b1f7438588150d4d2c2e32188e69613190c2c94b07811a02242de81fe960b233c581c5e915f51c4e3898050960306845054aff867a1b5a57ec453016611c257dc3950ae11bde51a85708deb1bdc37a4af9867a0c041b94af78772123a4e9c9d30f512bd63638af3959e209a578c30f0d952bbe1ca8aed8ae228ce4e987d48feb0e542b88a3308dd0eae034864d0e4e1f2c3fa4337870610241d54335866e016419a4aeb8aaa155c4db864f13792a3e2278a8e94770cbc51d4ae98cae07542d14ac5878e2b12573c41507492b9620a83aa95c7022c04788d7095a1542570c05500ae023c318869a95bf0cac1574add8a4215224fcc65713f12b6e2d48ad98c6a1b5256bc9f50d4d2b565688a6495a711cc568c7a7159f1c04566c8170d4d2b2e40c86a68f2720043c94ac98f261c1440e86a6958f0b5441f4ac58caa1682561c8670be2217a560ca2d102d2afe1a186d6957b1c2c3ee85949577206c3da4ab993ce123a55bc8330f612ad625c86ae956712e43584ab1941a1f42557c5b10b6e2ab64318a9110bd2aae0dc85b90b092aa62ae8aa787721642552c1b90b72182c2c24aa386360ab2550c28706d91ca63e686ff80d21bfc3944a9f86120bda54ec50b15370d0c36c4a9987020f2a54bc61d00bd1d463848750952b192436a4a93946a282a548c021003e287a547c61d0d3529d63108a74951b27443d44a8b8c7615542c84a8987722a1e2aa8594950b155431d85929507192c36b4a818c761b5253fc26300f91d86414876094fb146c24f4a7b895a1aba53cc78f14ef20a43e94a758c46017a39ac7cf0e69206638188188e73208439c4a738db210a436b4a71867a1b62537c63f0da929b6143837494d7143436c4a698c821b5a532c021003a2992533c3a300bd2996229847294c70c143654a61873a120252fc62700bd29762da86ac94b7142c36a4a59902e295e414882694ab12b4529c6ef0d55294625486b0949f12a43574a158042007450a4a4d8b5a1ac2525c7010fbd292629384a4948f142c36c4a45850e0dda521c7210c9601a23b2c7090ec9290614381fc947f12b45074a3d8a161b7251dc32d00bd1eb623987078e0e1eb251cc6e30d5d28de37086ae946b11cc519c7d710021eaa518c4ad0d6128be3c78a2d90521e9a515c55d0c861642514c63b0dad289e2fd885e944b164450688149447206440d87fc94430edc2c84a1f8aaa15d250ec4b30d551d3e409874e8edf1c2c3b74427891e109c36a47958e0e1e5250dc6350dad286637686ac942f15743514a1588aa11ca509c32b06ed28462d88a0f8dd61aaa506c8330fb9282e1ca8574941315542b94a07874611f41598329140b0c9c02f4a0388aa1a8a500c4a9093d27fe2c38585082e187c02f49fd8b0e161420b83a493ef10ec4fb49fb8aae17a42ec49f98caa01f23f4c8330fd127de133807c93eb1f4c414881693e7036c06c89ee93e320043f149ef8392072c4ebc9d7001127b6051847093d71c143eb49e9892211c44f3c7b10e161e924f2c7210e2b014437dc6fb0e29278e31b85928deb1bd400449e18012014437a88210e251d9e419876693bf1c7c410879e93bb186430b805e93b70d2436b49d9861e1b224ebc0690df2208c39049d58e4201a24e9c6c713a31c0c41549cf818612124e6c1ab0561272e06484849393271c4e482d505a206e448a49c9855a271e16582d11259) (ReplayFast.packedGroup 6 0x1bbc53d4bbb977619aa5e9c17b06e51be637c80088df709dc02886fb0eb91e16411878497a3027c09980d0979f07242b08592979b0b5c47f49df93be01a25e5c6e913192f260dc8aa2978f18ec2fd866d0d9209ac180836e977f2efc2c84bc58b761ab25e1c3010d912d5e5ab87dc9783116c4c04bbf8d3a124a5dec66d17771b2452b87fa952f0b2c498831b06d918ae30f8a968c5318a402e862a8f1320843c44bb9852a0d2417b4bb780b60164316435982c6059c500435786b201dc1ab4bb586a22ece28b86d89763141c282805e8a071404281805e975f0ac4156813f019d2eb64a8830512c927f64fe80290b0d1fd62aa87f4975716f43564ba990121a8a5d3c39512e12e960d6858494f329e41ea4a7f807229fa5d1c4550e052e86254848294070e54501857113d6203259dc5550aae26ca583cb07167615ba58fc8210e3d2bfe1c183f295631644558857093a71a8c59d848e91c71f8424740538d9e014a3d3c5f10d8d0b0613a867280a72e640294055838e165a029c8f310f6015447180e7011e022c26c88d308a6014c2a884b91176233c1dc82c111d6274c31d85910abe15843d388290f661f5a3d3c7a7104e11bc23886c70722180c58f49d388a61f8e3f188010f6e1f5e06b84928583238c22983b90582237c047808d00da01bc2db869b0d32182c33242c1811e02342aa839508de1e943d387ab106620a440087dd0f1e1f5c2c883d5172e18d401f88eb117e16f434c40538dd6233c02a88e311d618ec43d845300a613641dc82c11066209457f42c18f621f74249859705821b5a02ac0550d76014a3eac5fb0fa91ea640d87a88fab0e543dac9d308dd13de33587b50ff5015643d805309b2239c02a85ad0b62237c47588cf0aae17a43ea84f711a6114c3fa47d58bd2155c479805309b21b1c415881b0faa15c41ca8ba280ab015435586eb17412e8e27688d29743239c47586ef16aa232a02ac87b00aa14f43564b4790361f5202ac5ad00aa237a599c63513b521ee43d8b47166623ba5cfc6ed0d5d21ee0738b4711de014c047808b0aa21bac37788cb06861b5c475863910f52e762fd8a8b16b21b1a5cdc81b0f212d1e46b8b4701ce023c04582d7117612bc2a84b9989da014a5c2c55d0c8614aa5a3cb85168e23aa3b6c7810ed92e5e2aa85fb15f52e562fd86c697270e5423b4b858d9e23cc02984d90d4e205c414882715ff2d8c43dc6bb11cd1ed64148b848d9f13c4029405795fe0db2029c0e7011e022c029805710f61ed428486cf0aa11ed627e87b497130ee45afc48f0b221f864f887b68f6b1ed446f887b11b6039c047808b09b223cc2a88b8d11d617ec363882b10361f845c988ef0dde2e2446588d7093a1ac41d78a8b11c616d445f82e505b222ec5af88c297271ed446f887b01ce023c0458551171a23ac47984d9172317ec57a4b8f8a1a125a5c6c6f10dd6232c5c5c2d111dd2e2637586ef11d6232c2868b88970307442d14b558c722afa3dac87b1702014c02b85090f6a039c5c58b54968f1bc45a34b5596aa23ba5c5c08f0116154437586ef119623ac1a186d70c76293447147b591b6235c073808f10f6022c2a8850d0f6a23bc37586ef11d6232c5c4c6d9159e0d044738b878d7a231a3dac0e7011e21ec045855117121bc446588db11ae116c28686d90daa0d044638b8b10361ed45c34b8b970223cc46d88d708b6143426c87bf1056132c36385cd0d7a239a5c4c8d71702236c479845b0a1a13644758b6f0d4e239c40b8829104e1ef436584cd0db21af417888c6970f0ae42484b85904e1b1a5c1c50d15352e06367887b01ce2dfe047808b0aa12df640087fe96f714345674ae38dc21aaa560c6a7158211ba43dc0e70a7a21ec46b8ae3095e2c5c4774b77837216bc2c34b6b867a28a2509c5e916ed21ee5b588ef00ae014c2598509097222ec46988db08b614f426c850d10f6230c5098b79859e232a509c08d0116284a5b5c8db0a1a2daa5bbc5570ae52dd62d7858296e70b042cb47238e4601a25b8c3b90925289651286a696df2bcc5b14b6d8b56160a5b5c53d011a022c36c833d06ea2d1a5b4c6350d2d2d9e32186d496cb0d2436c4b638bd61b1a5b0c5830b360e1a5afc08b011212dc5a94b5d88b615ba5adc3090d95039e5ad80e700de01ac276852896b7039c2978b5b149e23ba5adcb5501cd2d66506882496af20cc3fc4b558116022416582d7118622ec2558b53819204025a8ca7106e92d3e31b855d0b212d360d08a08969706842ba4b4989621aba5a3c2d111952d162f385708a57071c2c940e78a5614bc07386af11dd292e0e386a30b26292c404476b90361daa5a1c81b0fc12cfe1a486dc81cf039c16588c281cf14bc59f80e696830d0436c4b3f8a1602340458a9b0db2232c19e832b06e52cf6051847481cf039c02b80530a361422073c52b01cd2cee3d988291011279e22983b9072a123c4f3846e81cf2cec47780e7162e022c04480fe967714bc3574b3986021b2a55cc31b06b527a655c8ae090f702cc3858ae081cf234c26c850b01160224035887b13d2040407349e981a6235c051845313d12ca655b88148e171e9406b870b0f621242382c2750cd91c0e1ca846e8adf035c248405580aa1aa4245856f11ce155c047808b00de01ac25988cf11a6114c1ca8a0b0fae1c143d5846f09b2)) (q (ReplayFast.packedGroup 6 0x43a602c03f07b1300e2d585849803270c31d89b897ff15844eb4bfd8c9e1682235c69d08d615d25fdcbe313452fe63d4846e97ef115c22c86f497eb25842d6896297e7118c0044bf1869a1b625f7c8e1114a27925f6c63913b52fae32189da97d3158c23087b897cf12ac2404be58b0e160c12081bc97c718ec4ed4bdf802a06444fe4ba98aba2e2258fc5b70b092c2621d83c891b716b42d048b7818e1222459c3a1070d22be1a6834b13c922ae2d886ac914f042c4f048a3896e1aba44fc8db001e002c00687bc91370a443dc4897872a25ba449c89305ce0b744884893922a0b84496488f85aa0b2c488488b94b22c82443c0cb06520aba441c2d705aa23d243fc62b00be0e8c2c4487984c209940cb487583aa16a2436cb6512a921a601d8037094121962ae8b0890ab2d9442a48618c6e175a42ecb3b10b317c42b848559536250a428c5570ae1210642089bb0be226b2013c027004a0ac2022c0890089212616682cf11e921062f585fb135520ee06b8902906f12140a0848090530044414483580b6046a419c03b007216a2414c0c310470ac4157823f037d0fbe1f783869043067c504401790da005a40dc8591041204e42a881a90232134409480f90ea2042406c871101d202e434880c900f21444054801908a201a3f9c83d10011f3e43287f28f9721843e747c590821f2a3e0c8490f891ef642e87c08efb20ec3de4035804600d2015c8370055006600c877c80fb095458f404580460112021c0230085006e040802d0035003e007807c801b003403e400b801601f200bc8af002d208644d80169037225c00b4813911e005a408c8b7002d203e4598016901b22ac00b480b9126005a403c887002d200643f80168fe7229c00b47cf9146005a3e5c883002d1f1644580168f83227c00b47bd90f2005a039c073002d01c60388016807700ec00b40398072005a01ac035002d00ae01580168efb20d400b407580ea005a01bc037002d01463be805080d31f2c03447198fe61c6237ec7f30df9002640980088e97204c3a5473390261cca397c8130e5d1c4640987108f77208c3e2479990461e623aac8230ea91d2641187488ea720843a9472790361c9a0c7c81b031d1ee64148ba88f0720a43de477190521dc2392c8330e491e0641987ba8eef1e043bb47378f021cda097c7cf025d026e3e7809a8e8b1f3c3e0473f8f9e1ee21bfc80106fd1a8e40886a28e57203c351472790161a8a392c8070d451c7640686a286ff1e0c1bf418f8e8a063a097c73f025d026e395809a80d31c9c03447198e4a01a2028c71d00a11c5e38b80508dfb1c6402840098dfa0022503c557140500a60148a069563155455849f3805e27ca4f7c03113dd111e31b8aa881bb00bc06e4279810a09e20b7c08302dd02e600e80b884ef021413b41a5803e06920d3c01f034d073601881cc877f00cc1df43c180660f021cdc02107350e6601083988083021c223401b80360102224c087089102de00e80b6963f023458f4a9980762a62573c02915cd2b960148ae4879300ec1e443cb80760f2a1d4c0290751011601a804488a3023c22840cd804a0332067c025019d034601280d085130234144428d811a0a320bfc08b02fd010e01a804293ef00ec4fb40e5806e03920edc03903b5075e01c81d681d300dc07443a580520e92145c08d0515077601c81dc83b300e40ec43a780520e9a1d6c0290759070601381c0837f009c0df41bd804e06f25e8c02517a12bfe2048afe866f00a419b4b6b8b761ac258fc233051527e64c388278c721b5a08bc117112e234c1a9835500fa2dac4138b1f050e27e42d9844d0d312f761e385a8942f153c2a4817d097520264148809142d209e4138b6b1756262c16582d7126223fc18d8bd982fa29125ebc17706ed2f2e21e842f0d3110c634984310d352dae3788b1f9312045c19e8bd90dad209e4c2811716d626223f7c8010fdd1ffe1a786d68ec7206c3b147eb8a1a26023eec1b70b091ec641487ea8e43113c2a7471f8c1a183c02f41178fba262c54b87dd1316045c18d837102fa2f322edcb1f00d1045e08b86f11311045e3ee898b06ba077c4688895022e25fc3538817103a20a440088270ffe2f64374898d176a1c7a08bcbcb022e17ac5eb41178e421f7408b898b0bb609ac5ee4117912e234c42a86350c7626142d085a3078e0f140e981d100fa005c2918175022e038c0b447218e422f2a38dc0510f961c6a390c7dd131625b41ae81df11a222545ef897f0d4e205c40e88291002209c3ff8bb50e421c7e36b86d5069e1454034871f10421d6c3d885fb13062f2454b47b18d9219b411582768e431a9c5da881510661ec440e88010ffe205c414882711a2225431a86410c7618fc4c280690b5e1c844c188230bf61f1436486c7060204b416b88ff02fa0db413581ef0ce616a422283af09d22f86286845b091d2f7e3ee898b17b2176c0f98aa3152f0b2c49845db8bb60dac54b45db8d7a261c2f586bf1302225c1b685390a8e05f40ba849f01ca02843538b6f05fe205c10088290fd6176c25f86d497bb19b45edcacb0ff92f6631c8bd78d7a261a5e3c5eb0d912a2e2a2869a8ff31a4c20986988fbb1bbc35686ef0d7226345ea897f12da16ec2da85bd130626144c483b915161f7c3ee88291066209c3fc8bc68f23206c3c883d697ab) (ReplayFast.packedGroup 6 0x33c63a581a6891f10942c843b58a2a0ed42474cef8b6a1ac2676c6d914e61ca2426c3431451008e01182c510991c2e22a8afd0a1a1c2a675c4ad093d2d5e0e38b56996719142ed4c5d88021b1a594c31518b921c659484928b1716e42c5483d8aaa274a011c023004d009627286c68047009401182c9059620f44388779897232ca1bec37d07c5036e06d849086331bf43bc8318908b1c9440a4027804e2112674c6370aba292a673c45508e11b6e31f85150db52b86096812915c129be28a8a6e99cb2bcc3644ce38a162152670ca570d8e28b43dc856908dd337e0be837499bb05f41bb4cdb850e07fa66cc50b16c9335e2ac855b0de933560fd81ff04ae0a2a669c4ad0d55334631d8bbc999f1a742394ccd8a9e1aa42a54ccb81fa05cc0744cc987721cac39f87d6998f17ec00b4cc5872e0e3c4f04cc38e4a2092660c55d16bd32fe2538482993b1854309805e98e303241574b9d80b601643184b9787760ef44eb433386620ccc02f4b578fbe164a125c24b031208225a6c1b90b092a162ab86390ae21c143c5ca770ff51e162ab8c711425056e0ad817e8ef731c42b8448d8372185430982ad056204fc02f43bf8ab60a4c3934399862a0dee30386c886bf156c14987b8808317ec2aa863b0dae2d5c020859115622e743ef8b430042100453b8a570ffa28243648c6f0cda04b4116871b06be1d7c3bd8277169a0d2418c40418c761b5c36a85550bf600cc5cb842500821ff43fd8b471686295c504857115222a14363837b07321e2c1df848d19390e6620081810f0a1be41cc8459193b0af4393479f80663302020c63b0daa10945cb80330dae2d5c0a985550bf631bc33585db0f3e32742b889eb105a1b1c1ff8040993b10941fe8040972f18ec36a83b90c762e5c28583b90c7617ec661866b0cda32fc2208a9110ae27ac40e882d0dae1a9c36386c906be21bc26c884b095a3272661c0330c7615542fd87fd0ff62d1c52b8a090ae22a4436386c90dae08b41c9812d16ae330638a8cba972f15542fd8c6f11aa1ff43fd8b4714ae15c45cb86c70712234426c84a7090132fe019863b0aaa17ec335866d088a0f342b889eb105a1b5c36386c916ae32ec096822b0e292d5e31d85fb04a209245428b570cd932f60ae80e49977109465cc15313a932de22e83b10925299e24184850286299a502c8871409278e2ae89e2996b00340078036996705f40804cb18a222a5256ec44d15b932be2508439153132b61d18b6c99570f544484ca9810e02041ec88cc994f144436a4ca58a1a2642651c44f0aa532861428372993311542664c79813a0332639c2850d2d2b361488c7906120b1c45e883f110224941a48acd193232843538927097212b436c8c6d0dae29cc47a891b0a2e18e4059806918e61d6441588250ec61dbc1548c9f05e932861848291102e206452b8b5b18be1b6427284e70e2a328264cc919096a12cc47a82e3124d2b36440883f117a0c241488acd111e249c36c8c6d0dae29cc31c863b1246248464c882b104a1d8c3b782f505ee053438c806913aa1cf43ac8c9f055202d4057810f08aa1c9c6128a4d123d32863b982f718da29cc0a689d4959b220445e830905222b3449386d918da1b5c53986391246326441588250ec61dbc17a82f7029a1c6403487310eb2327c1548091024602e435782db0dde245264fc1830446082a64cc881107e22f464c86bb12392b36440883f117a1b6464f8acc830f061c0d34c9f86120a4452b877116b61b2462f8c9905ee18040938c3e993b1bbc2a44c9b8dde228a64ac773192931ce5ad8c5f09ce13946394c998a2614445ad8c5f09c2138c639c71518e5325e2fd866a992b0bd42e786d69927138427188ae992320943c084ca991f1ddc4184c79858e31e2646c7070e55322e0be854c99130b7c4854c878dde1aba642c381074d320e27684828e531ca428c4c818c861b5a63fc54d0aa610bc2284a138342284a63ec6d5159e18ec4d94c7b89661aba63cc92512521ad463bcbed124531d617786d698e727546218a6898e327ac38e4c6f810e02143384c6d869629a252fc62514bd31ae35a89a098d32d1c2b94b7f984a1ee2073cb7f0116023c073855298cf13f42414c65806600bc249430780a21e8a05ac291060e02d2631c6d70c721aec4df4c61861a1b2a62fc30b18bb180c3644c5b97c624e20e2c561038a164a62cc38308120e9a61cc45508dd1d0e3a1816e831b063461c4c5784ee19ca62ac3a50b11314e13886030cd9314625886b0989f114c2474c4d8c16160a625c9bd0aae26ba2f6c4450bda19aa624c03f07a91d0e38c8742988f04cc04f80cc988b0c2c364822705e9310e1a6834b13a9310630388209003230c005800f001a200261fc4e90dfa1f1a3e2c00d0f892036006880c987b27443644c3b8c8626da61cc5d3041530de1d08480816b02d41544c3588b202bc2384c3393e21c72213c515084d30c628a8a94985f155c49d4c2d927a18ec49c4c2b927618e449e4c29872a0f52613c555141530962ad85590df1308e22b84590df130860ca8218983f1c943e88572983b20643b94c1b872a15e260cc63b12c52fd64b08bf50b6e18ec4b34c17935a18e44d54c1592ca18e44b34c138aae2652608c4570ac61c9a607c4530921303622987269817056c1b94c09801e002c01c4c078122))) (q (q (ReplayFast.packedGroup 6 0x63211ac25d184101ae219806a8327064c11a4a05814232f2479c053001a002c00787ce9023014c006800b001e2042477c0530016003c006883291d7014c53f48e7801a302246fc1bd0b11235e5168b3691a7004406648cf8b6e2862465c50b14e1231e18486c8918711dc05182b4917f155c6b3487b8c961b5c128808c86f70c2c1bd4877845a27923bfc01301991b3e1cb8ac0811f0d1c36c408d8aaa164a045c5f10aae2c842b9830103320ab203fc5ff0e2501b60ff81fd03220702035c3850795014e046806d118e01fc1a0808b00d6023c02988d309662812073c4b516a501b603f8abf00da1af44738639171a23aa046c8ef05a201fe03688cb0de223ac035805311a6023c045807f11ae129c2a5850b159e2cbc473408989c6138438a407f80da232c37788ef00a6234c58c8d5280df0ee45df406d80a6234c07384b3163223ba035c0531732234a029c0530efe023c045806d00d601bc229845511ae21ec44f84af0a36152a029c77f011212e447786a7102e28b43bf8089097223bc25788d70d9e23cc02988cb119e35bc56884d909ce023403f88ea9073053c248407f8d4e2054213881714ae29dc43b807f10722ed46b589d50e2a2ca43018c5f11861b24463822d1836237c5e482d5117d023602988cb0efe022425c84af08ca023c046808b0de2285c2858b5095a31dfc04484b911de12bc46b805311961b3c4798ad10a2a145c57c88eb0de21a9c047808d0116205c52b86c70d96179c180869711760dca57cc77f097223bc25788d71ade1b3c479887700fe20e4353881714ae1b1c365823115c21c4c6b585da95a31b3c479877f011212bc46b84b911de35bc43b807f10722b4447586a714de205c40a8a57156e1b1c36586d50db212441188ae10c82053c4f24ad18efe12e4477805311961b3c47986f10d4e0234045881714ae1b2c57c86d88113014c465877f0d9e23cc045808900da01ac03780e70dde23bc6a9887b1a9e227c26e8ad108e2028c0804d6f8d9e23cc2728d6f0d8e20ac41287a90f021b3c47984e50efe023c045806d00d601bc6b888d710f612bc2a5850b0a36227c22a84cb07ee11ba6b8c6cf11e6114c59288ce9adf1b3c47984e500a6232c3bf8601080623ac37880e7097212bc47788d71adb114c5604b8b86262de627386ca80a7014c5c54b2589ca0e4423740538686022c3bf84b900a6023c502ca470a9509be1378a0484e7180c139866c962f16b435648bb867a286a3bfc77f1176039c245846509761dfc45d808f011a022c029854f0a162c5c5a888ca962f142c2458b2500de01ac35f8528917722ec58b88ef0dde2de26b5c6410ffd2c5e352877f0916119458b4d598c061b24115866c884f2adc2134a83868a2a0a58bc4bb1aa51dfe047808b11ae21ec58b88ef095a35642a586ef0a161dfa546ca8d19e935a65798cf6970f0c143644b2f96ca2e1a214c1b90559108621084290cd51b3e36786e50dd223ac46586b50d72239c59788c6964b2d0446346cf811e022c367854f01ce01ac0378d6911de12b45924d698d9e023c045854f01ce01ac03786b70a5212bc58b4d4f811e022c2a5851b1a9d359e2f48b349acb0ac404e8bae9ac71a9c4fa85749ac317c42b94d5f89c21b1a576c5fb15d91ed62f587b49abb13743634b8988a62e226adc50b159d356625680e69aaf0a546194d55875e16826a9c48b1a9d354639f881f0d4d353e045808900d60b5c45d8d4d81fe040404e80e89a9703242414d49850e1a4a6a3c5e90bad35165c289509a8705045738013019d29a615882ad027e29a26a0c323064a017a69fc2b1055a16142c3813f082e29a6121805e849309245344d3d8d8e1b2c300830d0e2534ee133835b00f2198269cc4a9090134de20c814300bd2fce2308bf28263135c35f81550262046a091c7830996326436c84230296024409182530e321c8c4ea873d00123094086829b0f71160636884870b020aca69ac1d30b452c463028b109a6713b465f4d318042007c2bc4d2f80a21fc430447f391760034007800b0fe520f6147883c9a5b18dc49d4a0584e62792011c02314090cce0118332996b008c65a4a5f8046297a64ec02319391236011848c94cf008c5334c098046302243fc02310fd01ce011807280e3008c0384037804600da03ac02300e900e6011803890d3008c434403b804600ea419c02310652ec60118bb08c57008c31545038046140a38fc0230e3d2ebe0118bae94eb008c53a4a3b804628ea4ffc02313fd017e011805e93bb008c4ee4d2b961a111a694c3a7090d211642286a69a4f10241f84d25826a046a11ac2350431345e0118d169a470e545604d21865604e41574d1f8a1a1b5268ec6b906b5346e0df82ac9973108465c4d178c6a18ec41987ce831306240e648219412208468b4d19833e345e0cd89e09a2b16f43594d138b7a283a688c60706221b2233bc6770a9d143e22d850d15ed035606a850f181d343e27186ca9a1b144c36c4d0b89ba2b02682c45b1a0934261c685590ae9341e22686908e1b1c3400d4d058a1a1242681c6e30d593406229849283b309940ec427584ea0c3c5de4cff8c76165a67ec1750a9533ee14c84590f71107e1ec83d5083e112267cc38b13c1333e1ca8ccf15f5009e06b8c0e8047008c0134cf789ba1b2a67ac45509ba11c2679c4ab0909) (ReplayFast.packedGroup 6 0x351e2f88d469cf7190c36e4e599c82120a08dc8cb02350cde03c8e5882370cdc03d807704ce098c57f84d71c82120c08d84b3094e16fc73cce770b51387e15782b1060206644208e6710562d1c40c85791c3d39de1c083c882370cdc03b8e4109060964131826706ae12cc72286f1081e15141d380130702046c2d48135148a170a73ac9bf0c8626e270ace551c2939ce0058016866f1afc19b4e71838e278a72ac9c7058a25a219bc33702be20d219bc3371ca939be1dc8dce9c83027c7204a9f953e1ddc3514e6d852a114c6744e6b851e37b2734c0a1140a39040804e6790821b22732c9b70082270241ac3a9075a004c41a4e63881e0eb2730c1310a950ce602d805d067138fe35f8e3e9caf258418789369c7f38fc72c800d04be23ac72b857f032d397e164890a9b1f035c6c74e5d936e25545f589bc893312641e44e5b92fa26fc4dc899b1a56270a72cc16702be135c35d8afe9caf1aec71f8aff00ee005400883a700b6046c72ac8cb09ad39364208e4d1361394e4a689ad1ca32fb44d54e4f908215e4364894d061224da726c9bf0bd2270a725c95505c623e2724c88f1c8f249c163893e9c8b1bc434b4e4382ce057c26b4e418266046a71fc0790d7e38f603d835a963b26c458e89c29c770a4454f4b1d963a26fa71cc939126624ec223892e9c6f15742c94e359312114c4cb4e33930e15744c24e319292114c4a34e2f9452270a716c9ab132226a44b98e2b877228aa714c5750cbe24ec0d089229c4f26f464089b69c4b388c36b4c3b987626f2711c9ab0c8626a2710c6a7136d387e35389ae9c3b21044da89bb135a265c70c8d2c9c370b1c4a04cc1932e26d44dd8e190c86330270cc9b5077225e259dcb3b135615744d44e1793d6207435388271379358e2ab8d629c2b271c49f4e13881e0e92708c3ff187d383e0ae80a101d138362f485570ef5382e4dc84dd133d0f3e1dc8453079e1e543954e0980b6017419d4e0782022dac0224d818de23602702c1b90569328e3788ca29c07103c20a8552972f15745cb4e018bf62cd26ffc2870b6607f26fecb3708de11544c74dfb80be372c33b4d6f835635ba6fcc5b91b4537de2d085a90b5e075a6fac1ad13f937ce2558d4a9be312ac67980c9090610545d88333036a0ad2679c0c919e537be2d785a2914f041c4534ded8612231c6f5cc8f05ed03362428837019937a6299852f0901379e13d81f49bcb0f1401d4de38b5e169a6b2c2590d2d22ce459857f1ac9378632d86591811377e3a587169bbb0f141e3800b0075376e007800b001a206a6ecc05f074612026ebcbaf019e01640df423984720a226eac42d0791374e25a8d930905296652c8a629ba3011407f4a69837629a42c44547808a03f42a380f69b9f114c4e94cb38c8e32ca5d4c643175121c622988710d4d373626e84d08d1b1a3434082449b970ca4193805e9b93031c02f4dc7895212726e2c2d705a223ea6e1c90905d225920adc55302b615226e0c23704350be617e82f905360a74186830b13c136fe0858c249b7b06ac1564c938966321a044c81714ae31b40448c930c7e329a649c34d18be324c2ed8d3c811331b440b8a5718be1b6453985130bb627540448d3c9b77085c0064db9859624ca6dbc68b0a9936d60bf854a9b670c7c18e805e9b630a3c4044daf87ba2792584c5a31612169a6d6c771177134de158888e80a7014c69b4a6980a629a269fc0531a7d0cce029833294bf014c52f4c9d80a63272246c0530919299e0298a6690ff014c43f400d80a60032005c0530015003e029800e9763014c5d8462b80a618aa281c0530a051c7e029871e94eb014c53a4a3b80a628ea014c053005127fe02989fe8087014c02149f780a627da02fc05300bd277602989dc9b5708c418c445788ae11644f744f994d6269a27ac05309f213d402f4da9827631c2011c0c9004535862ab8d609b4f08fc0e04da580a6010c0fa480d80a6003c4064da380a606e45a68587082e29a26d0c34312cd367e2a68551082211426a0c0531a81008e0298c710562008c11f8d9d82860ce26cdc24304820ad233bc0c5055d19d633a86768f8b014c00787c49b33127c6cbc09d01c9365613281d69b27014c27d84ff00bd1f06029800d0016003c3e04d918dda34526c7c3b9088e1f8424a4d8d88660e141f84c2182ba3082343c54d0d0e152a6c5c55515f536262f5893a9b0f16ac2d14d85872a0f3a6c1c6f11a9136060be85509aff1d4c3894d7d850a0dda6bdc1670a9d35e602986930d220a14227850314761b42071c0e300e135de2f384410d2135d61a48295058535ce22987d49ae3010449e453780a614dc0bd871f0d2d025e04b810c9adf07440fd4d67895a1272558c3951561354e321893a9a9f145c36c814f092d351e1dc8d2d8c862ac21d5c7810db21b54265825308460eaa42cc55710b134661ca8cbd87722ac265dc295125532e666186c6996b25340d08912995b254c2fd894c9843028408d4c0980a6002c65a4bef8aaa15c25dfc93d1a5a24e25ccc0e1093d2e5e6198b4e901f014c006800f0016203a542c26511cf014c473485d8bd22a1232fc5c910b9197632e807b0cbd2bbe2aa8aee971b007c68c4b5180662e5a566c29f15992cbe4318bee9633155c6a34b038c3a32b257cc55716052b460438cb894ff00cc65d418d844e)) (q (ReplayFast.packedGroup 6 0xe242a385af074a0174207821b1de201e41e5851f02ea3b9c26b8103023205740388197094a07bc0f884bb01ee0db405183011cba1a9c77b88171b5a38c277bc6a715a6205c6d689469deb057426b454780f22bfc03b857f07120e9402e840f04360a2477885c50a3e05d4773815509ae040c08c815d00e2065c2cf84a509763bcc3538547102e38c43b88bb906020db2779c955137a2fb44e045478d4e205c3b8888f0a8e0ab4051830115a62ee44a34ef18de6055628f815509ad3bbe567895282ab05542a74eed818e374a60ccc1912cd3bae11d833a9dd3276c4aa4ee78a3e33f2772c44712913b8e17a814b021d3b864c9856f120d33a667488f49dbf0bec17b824d04153b7618789429db707bc1b64ed987722c1276bc29513a53b560598ad29c97392c49548ef9bbe069243acad302562b02419c8ef10ea20ca769c09d006d216635b88589d97260c765898c9da3276c4a648598d762162764cb65129d073e0e781969cb70b2c49e4e4f8352065a56dc5fb118d216642c8ec91c7e2b6c1d44e1f836a0ab256dc4651c9a0e2425e83a7081e2b6c23e8e1f1c2f25544d789bd138221441a48e169c3f0fd472686a7102e207453b8a570f2632a458e8e1f0d8e1b24727812d003e08b461f4adb8b7e316475d850b0a3e147428d8e5b1cee074c56d4ecf8082259a766c4530ef53b2e4c4804113093b2642c85c69d8f0d0c4a14ec586120bea42cc6bb10b13b0e72082b299770a3c65d4ebd9682258a42cc6b710b13ae632b827f1c89216642c886d8712142c43686a7102e1b6453b8ccb1d5f0d244ab4ccb86923af2414c1011052332a42cce3f1d5e0e2462c83a70752135c02d840f18423aec75c84b510b216cc1438e5d1c8a1a9c50d8817103a29dc4f88e2d0aea197c75fc34912a1216675f885913d620743538ec1924e0b4c4864ebf9106271242cc883135e21644de4ebd929a21644a84eaf95ca0e2462c83a70752135c02d840f0672040c6108eb91d7611f465ac3030b662d2e71386a7102e207453b8a570ee227c47168eaf0aeb255c4dc8beb137d0c0e1578303102e1a9c493896905b224fa181ca770aea0d2475e8303137e24a44a08557169515d64a68951196a155c2ba4ebd8ee23a445dc4ebb89ae152c0aa8d529d73129c53e4eb19d622532757cb3b0ae23abc32f86c51772254275bc957068225aa75ac6431655389e4aa89690682389a759c9510682259260ec1a112812b962768ae4860725344d78961126e0c0c60e86a69d630cfc4b04eaf9cca1b2c3d38bac9d571b5c751cea30c7618e44d94ea3936a190c4dd40ef8d7e03ba3dac98b137a27044cc87b513893a6e16589369d2b248c4bb8c051211304e60989909c7326f44bd89b7138226644e28b6316b2111a5dfc163181109d62f5863704e903be35d80ee919713cc02f40ef919603ba08ac98d08a6266a077cbbf0afe045420a84d9067a0e2474d801307020e8435b8e9501de16b42dd8eab1ace3a1c74b8e85166e1e943d48a0d105638e47588c9512a11ed622987b481df1adc2bf841509b20cf41c48eab1d5e1714751849d094a058c71e80e506b623ac077825903e93a8e7138af31d323a8c758cb5b127a2d8c49d4eaf89b20e242d78ead094a058c69d8e3d11d616a2756ce471d323a145668d6d12613aae75483569d2b04545df857f082a0cf42dc85ab0b6e0d5c74a8ea99b960ab2753c98b12aa26f44cc89b7127e114c59b855d05223232752c927121a0b7c49f4ea3931a35b44cd4e3d80f238f274dc11509da3a6a750c94901ae23e271cce3912793a7e4df897d133626e422389c29d3b372c7024e9b95ce045274cc9471c622b0274bc947159a24c2748c309060a24b2732c94d14c62582721cdcb055d35961338d64977f04542768bbe9c7f10541d34bbf822a10541d64ba98dc62d2240dc98d133635b44e247cf9a820aca08ac6bb02290d964d78e6513890d8e16b8904822b1afc08a411b9026206c405880717521f3a08ac6b706ae2efc649833d148e046c2bf8357177e0e8c71f83a11c863a441ad807300f6114457f825904be135c08a805f048a0d8c1b2854e9d23046c5df857f067a16e42d58a471c860d6c03d8aff067a354c23e82b11d293a0e4bb8923136626547418908992b32044a78291061232544634bbf823615fc5df85b70b5a16ec4658e4306b601ec54c8aff09ae39041588e911cdb3a5c73689329d2f0a3c56689511c62253c4898ce912a539b649e892b127624c44888e6d12713a46252849d096228125dfc11b11962efa5d4c45317512efe721835b00f62bfc12c82630afe0cf426b81031c820ac47488e97177e15fc2e28a99094a127450280ef03e93a5e2dc8e95911e389a749c94f1a8a244a72dc66111dd2efe7138bbf1cb53a462d585af1d1e135c0818e871bda1b5c35388170ee230ac71d89510c72254a747c40907060e925dfcbbf0d4e37b64aa89bd138224fc14885eb1bd92efe40b86d70ee22efc71d894f0c76254a746cc2109ad3a2e6e582b29d13255449f829105ed3a1e4ab8acd12813a164a48acd12653a0e1dc8c489d030b344894e7f930e25fc4b6898511fe363c4c44e7d92ba25644b1844712cd390e03c8aff1c850c0e148830305ed39664b28c8112c5046e35f811a996b32d44954d539cb2135a19bcd531271046e19b811b06b5) (ReplayFast.packedGroup 6 0x1e403b86611bed19e62bf83350b5e392210dc67904363b9233ccdad094a3cbc24e43359a4a3b0a181c86d1e2e004c1c181310d6e1a3426b8103002a1aec35f838101de1bcc03c80770436292444985b316960c0c731854f0cf2075c73c4303996a00541c4847d0606208c19a4b4b996a135c08183891de23cb4220840f1cc6372c25a8b4b12aa27144de89af127e17c41a48e6a96971a9c40b881d14ee1e4c74a8c1d123e25cc60289049127135c08186b707122d2c778840f112532d66db854a9127170c26b811300be0a0c37883748de7135c08186b70d7e04c41c48d251c8220d47968d3319691a3678b838310da004c1c08f3101de3c5c0098015070621b435d86bf0afe0e841cf85ab0b72135c0818131112601dc089821d00be1bcc34683010d4e205c40e877113e22ee4749468d848a1a3479548939a4a390479682b311253cc6252849d04363cbe25780e49e5b1bc41b98f2b8d1e153a436c6b70d7e21b47464ef59316114c4cc486d8d7e1aec77a86bb10d93bd628585ab0b723bd2794c349129d3c9e1a1892c9dcf1b647738acf1b413c961a189689a8f26344bf896d1a8e2612791c45315ed3c8616882d5122910be217843d0d2d3c7e36c86d51e22190c7734f1d8592242278dc9210c86248a78cc34312c9358e00b8d170da930766b188510be2307278bc6bf00513c561088196983b30744944f138c72270a50bc6f1142d3c461a189629e1f1ec42ec4e2592c20d0c7124f0d863631c277fc3431dfb25842f889649dcf2a6c4b24b319662197a760c99312ba2c2c4ca4ebb930a256c585898680531adc0144eb7858e244a758ceb11c493a3628586bb1ddd398641389be95cb26e41d4c9c3109a25aa13ac041129900a6014827501e62b9425983a90b6231641d3840f0d763bf475d4e1d959a24da1d4c02904ea12cc1d48db58dd61aba1d4c02904ea12cc0798ae5071231641d3840f1d7636d42858c870d761b647588eb71dce010470e4275875203ce35b80f309da09d25accb5916c5316e5668c5b1279363e4a78953109a250a21acea313b509d60798029086a09d435d8d8e9b6b146c75d4d8f8966120c2d685b70dde326c6238ec109ae15242158afe84eb10d401485bb0b5a16dc35d857504ea149e566852592220b3449642759226253c4a9892b128609d44a8443581e60e8c2bf8ea901e600a42bf84350d763bfc2d684831a96032c6c78e8d0a4e14946cb83cb0941363e2db83a31b1e354e2288079085e354a6c7c4830186352c2d685b71cc2142c5b28d8e98ab2594354c2cd124510d62bf80f30d762bfc03c843508563bfc2418d4b019636d2079c0290afe03bc62a8ae71d1e016c35d80f30b7616b42db8e6d095a146c74640f380ba016c7478ae70b7616dc2bf8f0f055a0ac478686a91e2202ec07983750512095412b819700e53c367868efd1d1b3a3424f4f0d808a3c34788c0cf013e3bf426b4f0f86720ab2786c6af06d6353410d80fe998312e46434c7d98fa3302783c9d10ae1363e4a2894f1b1e254a76ece5f1279363e4a488f91b1e2542760c50b1df500a601484ed15cd34de57986ca94b329643534c2192b635b44ae48598d963a444958af11285046e7488edd1255046636586c7175a17ac4a98a6312cd00a635b88590d7604642d585b90052397444187cd111d00a642c81190b7200a42bf811b1d1e0e9402d851b09ae39046108a7d095e34dc760411b8d76216408c85ab0b72046c44786f392aa26f449389b71316266414a8b850aba114c619411b8d76216408c85ab074a103c014811b074a3a3c2bf83390de53c1675a89688f9b12d46a5411b8de2285c285851d023609fc56c8e4482370034005811a883b1b5436c8eb30c863b9a08cc0290d76216408c87cd083937b621c83ca8f9b146c2538d5315fe10cc24e441d823215fc1c48e8f074a016c78285af083914667578a28883b122c25e851b09ae040c7208c21056212941d783cb083a14643538955138a0d246f64519902e207452b879313e232a475185751dde1b5c0a985190f9a3c1c785c9db12a53c1e7838a2b0bd63c264a788c712713c1e454895118da1bfa782ce8f0a36135c72082b11c913c0e2f5866c9e033a8c779c9db19c73b1c36b46f390aa142c76184d68233338c37981190afe39241d18ea899c71bcc7798ce31dfb142c777cb651dde2542671c57f1d1e135c7208d36823315fc08c86f38b5e36b208ccefd07463bcc671838902321bcc7244119888211442158d53096a046435346f38de6152477fc47d05613bf61d2840f0de6338c72485490a9e12ec07982b09df73a8c36a4ef992a62b3449e4ef792a22b3449d40a1814200da6c4cd891279200e3ca8802823320745be87931d2a046431c86d70cd617ac75b411992f22494602890a80531aec077807915fe00a408c86f102ea3bc46e0c68f06e9046642c80290b7216ac35d807915fe15fc08c851f09ad046603b81db023201c40cb8dc1055a224e4498e5c9deb3974353881d13e22d947494ef18de20552773c94f0682258a014c6bb00f22bfc10d8859005216bc1e58ee5949236b672e85479d461a9c40e89f113b625444a2894f1dca254a10dc1651de900a635d80ef10b2086c2a3857f00f20e8c2288ee7005239222a3c85901de1aec10d807915fe0e8c2288ef0843701e457f80770afe)))) (q (q (q (ReplayFast.packedGroup 6 0x1a2c4b2812705c60bdc484833d19bd087602e881714ae06d423b85f11d5234cc10e8b871cb111de4bb89b3103a27c43e684ed00861204253899507722c4c5434181903a27c428582dd12ca1bc472285490c6a129c5538994811b1aec2e284bd011a237445089a91c4625cc4d586a7103a27c44328a2b1552392a046c5c50d762cec6db84bd0d7e1a9c40b881d011a29dc4f88873116a23c44dc89bf12fa26344ab8d8b10ca28ac6408ad7072a2c9c2fa8180811b2cec0ef8667102e207459c8a7714ae1e4c23b829f102e295c53b8b391676077c4618d6116421e9c116808c9187205c53b8b39167625dc56b8afb033208bc461447788ee39744bb893b15f60e6471c4e5d8be234c457d88cd16e625d20c0c251030210943cf8e5d1885230e14f8b3b03be205c461808d167326144c388d110a62dca046c81714ee02346988afb119a25d45b98976811b139c40b8a771b5a20744f887710be21b144728867136625dc4a887130e2e023443d8a0b0ea61d2c64f81a505360bd2461ca57145a1e9c59c8977130e0e544614e5d984621d2725cc8104a210940a987289c7317c430288e510ce25dc4c3839509ce0b8c38a87a18e1e1e8400d841e88ef29dc5168a570f4e1b2c4bb89871276282c1ca82a708ed38a61cc87129c4f1bc45224e218352084c1224e1781760ac26fbc6f102ea29126c5c9b912fa362c4c64c419e221b5a1f6c44f07d90ef632483bd0b21274662089d11a2136de2e285c28f8b002c3e24c6189ce318262ec4050ae12fbe2f3857287db18341f684ef08352de652b8a770c0a31745f74a91806600c42ca408d8aaa205c53b8dad103a27c443d8a9114ae28b43698153011a164401884251b6e1ca25a2c31716f103be1c48b4501dd36de28b89d50e2a2b862738ae10d9536b61cb86050ae12dce40b881d14ee295c4f88d610cbe1e9c5908a2b10f632041168401025a1e7a406ca7714ae022a2e2c5c50f471aec35f8e5c8b8b1afc35d881b101a17143d181b90b12179c25e843516e51e8e40686bf0d761e8a2e2c5c5101b16e435f86bb101929a602e8a689b03113c02f42e985ce0ba447a4d53929e190c4a84d478186121a699c3490439349675189db1069328627384e50e2512360dc848d0b11308646a88990e51301606282b48abf157c2c84421884210943fe8b431455146628c89c2975f30644ed4b73911223144a2894f12a618ec353881d102a2df44f88ab70cd61b5c36a8d6b08860d443948a5987722dcc03747a3886a1e8a465c2cb125d1e8e165892a8cf3032c33c43fd8dfe1e8c1fe48b386120a4417a43fd87aa0f5c1fe844890db145c36e47cd89da1f3242cc3f500bd203640686a6906b0b54489480d903a27c474982d51019206e2bd80ee901b24845f589228f9f0c0467247b58db21b546d0863b1e211bce4be83b9133519e627a848686d715241b5854a8a8f002c406405593e2015229dc4ef119513562578d80883b0d4c20e433589da1202181c1bb0f9d086e32585908233190c5af40f3990226fa014c21b082a03bc01484ed10d900a610d84f101de0c0c10d84150d761afc26a80290de6105426c83890afe16ac2d783a101e63ab43da8ea914b103ce1c0849d094a16ac2d784d901e612bc1c088b281e7391c7438ef916de3bda077c335043610541d6821b09e203bc2dd821b082a0cd441a86bf01e60e042bf83031ace1aec08c8ea90b7639b208cc4d90aea0464751882b168619e45958e9281df086c27880ee843b25444a78b0b128503be35f80f3070215fc19a83030436136435d80ef0b8a08742a38e38843b127442c8ea3082a12bc6a18e9d180903be35d83350d7e03cc2bf8303043603bc2dc838909b214ec5d78015082a13cc02f821d0602372c40d882b10321a9c753421d850a1bc41b982450a8208741308c728a7710541c0849d10b21364279853d0a7612bc610805f18e60c046e586350dae3abc3658af31d493086279853f0a7a328402f4859984221642ba4c21905620643538e2112aa3c144de485989b2216459c82ac983b246c4c98995038e38da40dc6cb1035296652c881a980b1b5c1a48e4a975f206c7138a599d3229646104b4b9d462afa524c555154d224e01d8037094521b62d683ac906b16dc1d646f389da0eb2346c917059a2562269c995159e265a19ac4ed04350c0e269821b9e2e004c1c1838104361aec181868d0de61afc26b8131199a359c20784511cc601e42bf85ad0b760cd473646f38d1a0e0c35f801302620e742598d530a951a361c186bf09ae16dc34688351cc61bac0aa468d8706004c09884b319690c0e35f83031d1919e673e8964883b09fc1b943038d6e3c5c35d821b0d7e16c4285801500260c0c29a8c8708390c0e2d8851b0dd616f42db850b071219e473183ad0aa6017425c81bf175e15d465d83028cf31bac63d430396760c0c71487d10fb2283439287951d06351c229891b170a264a181c9731306264473789a884373c5c077886d06060e0c26b86b70d761afc009813107020e2410d868d00f201dc33085c70b7e16a40f68e4d1c2e1a9c40b8a7714ae2c7436483010cf20ab470a468d87121adc2df85c71c9a34947208e170d1a18d42d4867903da0ac470a468d8d4e205c53b8b1d19961b5a33cc5c70b7e3b6c2d4421b8706005435d86bf09ae004c1c0821b0cf2) (ReplayFast.packedGroup 6 0x350a1c1c3831a4d014e12180529ce7024476f4e6d96761ee25d7c39512890da61b481fe96172544585894e885710ac5d78e658dde1ab2731c8ff1cbb0b4c48c4e41836634fa70cc4150b05370649582c911f1363e16489069aaf0b2447f4d2b92820b144b54baf9a56363c6958baf1a561aec6ab4d7791f60b4c48a4d579d462caa553c643154d353e4ae82c5126535166058805859e23da3a8c751100934b60d989fc879f114c2aa83ce98671bbc545c4b90d6505fe0ab817e83830a1c0fe81ff0322369c0e0837704822a2a1e7cc33079d34ae2158c8d8dd61ab2605c2c5059223ea19ccc8d055e0ac419c8c0a997b08fc02f43cf88a6155438e89eb072a29241e785710c6a35da646c09f0266033a4f6c6a113da0aba644c555072a10d263ac41908221a6a598c9370bd224ea215c6b7085510d6646846e88572cc4215894f0d7610d262ac93d19122492610c80307ad2a9e6198aa6969f1f7c53b80ef81de14624efc3950ef5206e13181dc901718ec4e147e18c7626b231bc4190c6510ae046842b0c6e206c28c4637811a10ac59886bb0c5215d6014851989da12cc2404449801a39ca215c6bb0aea10ac35d808d089216ec5988ea317aa359c1d78f0b18aa17ac5a78b430ffa276c31b442b8d76023422485bb166210ac4c6899b12fa3a7c22983b90fca1cfc6cd87d71982243a215c6bb011a11242dd8b31097a10ac4b789770aba355a215cea313be1f844a889131a8a14642f58b4319821ff438244078856101c22847e19d46277c63a880b0fc2308263ac5eb1843248c62a8cc116af0b4c48449df92a626ec2ae8b569017265436a86d718da10841a68c208fc3157422387df14ae1ec45e38c750bb114664a48e31122623e41dc81c70fae1f842cb444988922cc428c44499662202c2248b31011a09d435d8bd50082259c75a89ba889311244c6899b13622cc44e188f110e612f431d897d0b7f114c1ca8a49197a1f7c2ff85fd0b7d11262248b31101726b431d8ed08893155459882750082265c45688e9131238d44bc8e19072a30c440582950f661f7c3bd83cf1492353c30284490c96277a5abc92510162d5a3e6c00b0f993076166896684eb09d44a94b318d762cc2414c0c9096e20a22a8c6eb0b7a01140be84b901fe15446a681631b812a4e1ca82af055a028c0cc8a9296630234375808d166213b4259854909021a0c0144b319a5602342db8c1d129e26a44d9898512ea26e44b18395060a2cc260ecd2b183916fe51685bf166d307604685b70b7a30746b383af1996366c6968959128a370c5954d2d9d6231541ca8d2c9c730b344b24d2d8be234b2665c95b059a246260ecccb183934ae0468d2b1c722f544c94e399a5602342db8c930b7a29ec60e4d8b80260392695c08d0b6e324c2de848b1a5530764b7899b132a25fc4c88deb072a307432f4d2b9b16332e59d8e411a56355c7578aa70fbe27c453b8ccb1c96114c1ca8e390e39392e1a489468b7f16fc2394c1d8fa2283460e4e41967634ac36b4d57922e25dc4b6894508a6355c5c24e39852a2532695cdb71b86354c3218453077234ac4914deb8c8626526e1c64312ed36de32189869b3724a4166896a9b172cec4a789b31b1626e22dfc12b0b7d362e4d48985132625d42f88395052a3b32699c44f1b9534ae14a8c331609337e14a8305170e0cfc6f54c0d981a2662663c1bb0b1118de4a7895312a218dc382c95312261c144a14ca9886e0fca64ac967059a249262ec2d112c9302e11f813500bd10062008c5c96e724dc2aa89389673253c4a98945129234ac4a848618aba2182593c2d112c12c4e0ac816301fd2c3e7328aa98d8e1b2c65685fb060a259a53fc00b001a331c3e5480b9c6a202a461c28106d9202e14a87b88f9b003400787ca8f9305ec2a747a39d221b22345c0df006d171612e819503b913d66cd84f48b7f01443e484ea811b02342e285be8d0304e409d82ae8cf3265c020899a8c47025405c460d8dce1b441bb817714e914de0b38c0a88ef09fc3298536865b188c19686d0883736cc1a9837287db004406742ef836a07d2046c6b701190b7646883951951023604686bb0d7e1b5436c83491aa5092e043808111aa0ee41eb421d96221a745924181850e1bc46e5836e8263183401483ec811b1e8c2e286bb011a26a44d586a7103a27c443282b71901023635d85c5167612f404688f1137226fc4be8e750d4e205c40e8a770f6227c44328a2b190209442128a7f07661d543cc8b0f0692092c2fa82230ae5023604686bb0b8a36dc09886a682ab0c8c70f41319676142c40b8a7714ae03bc09885e70d021a1434186c709b20604318840d09ae1afc24381551c81060640b8a570bce1b240c0821d0d7e0b7210ec6bf12760c244a841818d7e0872098c81714ee03bc52b84bd0d7e1f3409881810be20b76784881714ee17c46988a5716421ec43218b731902176417788c48303205c52b895112760dec0c0828705ba2592098c4f5102e295c53b867900be022c24380c902620a1c6e14131890e03246a3850b08ee06ac155880b07d2106c098868b06ee370a3e6c81714ee03bc35f87b114ae206425e821f050608740c085f11ac22c840cc8301048a08042ec83370da632520c0c9b312ee254449d881714ae2d6c26c829106122de443388e50ee211940c082dd187e)) (q (ReplayFast.packedGroup 6 0x140498ce107351826516845508de100c3c183950716182414980b7012602443dc85d11b990a4e516846f080630d414986f49f2f1434540457b8af61462641c4b31905235e46b87b29f2b13e44cd4f938dbe1b4453a80cb055d3dc62868c4e97832f047b8897e9d8f0d247634f91933a269c2f889a09f1f33d42398f8d92fa0e544d84f8b8686257a5e0cf7117813e2637588aa9f0f2afc4af4f8592d613744ad4ceb8a4633aa71fce3f090936ae36386cb07f604946d54f839bda365a066c4a901993e0626c8d389eff387c02f4caf895232ba066c09d019a32be6578a00819b12a40668ded80f2059454c8dc6819b365c0728483002614141d3409d890a033404e8013139728046f684a08bfb12dc4e5407f8bfa01fa7bec3b3076e275a7bdccd70ac61822149c35f052618247bcc5650f710fce21983f29eef01044d14f75938226dc4f189bc9ee70bbc02f4f7188aa114c4c74f6f9b96230c02f4f6d83a609ec0fe49e1812604a44f04da9819612dc6d481009ed7037c6f285a89ed3127c0708d3c9e7f3d6c4c549df931a16b47268f3f1362277c4be4f67859e24323a1c1bb0b0911260078448829316bc5a64121829204843a14f65859224aa7b1c5f70bf21c5a300c91505d623ea012c60100493d8639f84929ebf26344c48b91130539862d585a09a7b002c7304ca198be328469e4195832a075a680c10f05f517be019802f1a022262138c5ef04e219b2438c033005e21c444c4f579eae25427aecf5912c93d6e4bd8395135d3d664ac8af912c13d5e4a28af912993d564ff81b7836e017a7a9c74903493d462d68cd89e9f35cc4ac4f4d8b6a34d27a5cb87128d3d264bf898912da111c4c24f47925217ec4924f4585960b5c47b4f43836e07da7a0c1b30b113cfe4df85571361095649d893d178e25020c9c25503252a264be899b151226c2645c4b519150a0e14181b503fd3cf602280f69db326cc4ca89771db2248a775c3711dd60dd22bdc57b00513cee0b8836c9e7326f44d785f113893cde0e98dee9e6b0e142d04f3385b223d2798c4b716d5272e05e848489eb12dc6a580c909ea12dc4e580290d6134d632d8d34837b27f45f281bd00ba0e92797c639132a35cc4bb4f2d88660e1466c4dd79bae208a795cae900193c761a1896a887310e421e85a09caf1b1c36585fb1cad096e25c8b6a84af096c12b85a284c3097413085a29b8735846e14f1792f218e44bb44d392d60d0c26949f799b223ac4fb85a287930f246c74eb5807200ec2d34e61801e003475a4dc3983625da6c7c5a70b4209943304d53931218e44c34cd98b4e2a142d04433886e10cc2d0443b8b4610ec2d3483d877220f25a5cdc312e910ae37585bd151504c6098851b0d7e10aa585cedb121d274e2ae85d88f832d2c4b544d39cc2270a098c6a509a61bac35f8d8f08562c2c4e9850b0a3a147c4678cd91292253c4a389450f8225342aa81311aa62e220e0c6eb0b7a070454580429d633ac44ac4f098fe61f1416f88009e0b2afc4084d4d802a2f92269c6bf09a6336435b8c7d929a253c4a9804112ad134e3528d8f1616274c215851f0a1635340218ea51cc61aec269845318f93536619817d097235342dd80449cfb05f473e4ef182720dda772c601088a13da23bc47713253b6e483890b00822412577c5fb15dd3b4660c86d69ceb39d44b14ecf8b0e09042c14ec985a61fca6dbcdb713093b1643388a911ca2792761c85f114223744f24ebd883218ba75ac03b006e1292759c6ed1755309e4dc8c2713613ac64ba8dc3157d3ab62f8893a9d5309f40fe4ea792c20b3448f4ea58b7639c274fc2c5059a2442598cb3112790eb620b83ac9d3b0a6400449f993f226224f4c45313d13a6602d80590c5d157e02c81bb13fd0eee1dd855e9d2b0e241ea4e918b6e31326b8c28f0e4d19e649c89371ae2250223bc679132104c613f865308ee0ddc6e581310ff13a366e583769d071c7c7224e7d897235324e9c42b0a16274c61686d493a72c2c4988933127210ac28f850b1d061aec65d893b0aba274a585ccd912861aec5854e759d9e2582738c1b91c8207ee0ff81fb04ae077266cccd90855397e73889149b9f1bc413f860b0ca61a4a6c7ce751b1e373c4a7855d1cf9373e28f850b1b9e3b242ae8e911d1a2b342dd8c331502397a748ce830d763c72746c555150226b26e7c50b1d7a142c2ae86bb1d661b626c7ce750a3e142c6e7894f1d7a363c35b89b89b1f26144c984531d1a3a0c6c74e8d929e0c241488725104a238443188a5136a231c36a86cb168a2ca436c84050c7e22ba6e7ce750a163a344a38949053e25141dc8cbb1b9d3a3666c8e7493a7114c39589d30e7e0ee46078e8781ae23f2741cc3302fa12e42de80451a9907060e08d909cfb1aec4a848078016003c00688069ceb10ac4db8e750d6e10ac4e286bb0856262c4aa82911332114c3928825136e22c4476886f137a0c243648b45190230c42fc85f7115d39e63f7871c9ceb157435d89bc824711540914d3d98be34f233bc3290ced373622a8dcc9cd3199c73a4123803a048a410cd311041070637881c08aa315446194a7f82ba39a229cc00f14fd11de29c84769af31bc46bc42ef85020bba73ac58d1d4539561488ec49a8b0d746a2432d8dce0cb26a1c29f1ca9126621c849886fb0fdc1be4d2788fe) (ReplayFast.packedGroup 6 0x16bc5db463d86561ad41578da3019e2edc3408a4486d31adc1b481b903320cac0ef81f306de0cf431e86a7102e29dc7298b350af2155c4bb8395130d18f614f88ed10de26bc4de89a5131625544bd8557052a18f230bc2d712150da62da8d0280e7179c03a8417081a104c20c8b771a8e01cc310861706560ab463881ab00e20e1c02183c31bca0da47b6800b0dd205d46bd837086d30cac15681990b6a07cc35c86b70dd20dbc19e8369132226646098b348db718e44e0436990ee29ac4ce89a1057f22fc4d1407380ea105c20c8d4716ee01cc0e881ab032e0afc2f18628857f16cc14381f680e701cc18d830100ea105c5bb840d00e20e1c4198de501920aac0218369057e16cc66d42bf8bce18a435d82be86d316d41b486ac857f21dc3538817102a295c55b86c910e623c445a89c31362269c4cd8eaf0db60afa039c075082e2ddc20682af055a31c40618199035601c41c38887075e0f0c6f2859f0b3616cc2da81f30c521af435d85e31076002c0ba807306d920ee1348073867a21dc3538815112629cc01888e700e629ac27c883b133a1a74700407391aa215c4cd889f129101c60388072910f01d420b8419090212cc03a841716ee31c420682af01860ab40d583871bca010c7b683c3001637dc0ba888690772adc535883b0925239e40a8ab7102e21ac47489ad134622b415f8996910f18a435e86bb0bc221dc2d181c303d20db419e88e680eb221c6e58f7e80e701d4039800a91cf1a9c449c8150ece224c44c88d510ae266c4a48997113f02244c7489394d620ec6ba894a90ef26944aa899910db14345b24869902e295c3638f9490670abc7218053082e121a409cdb306aa0dca408c4b91421203e4c584dd1349203632b86550015201e25d854c9003310c43689d48fe71ba451d8370857f2ed422d850d14d6341411982bf13a91f3648082df12351f2e065805e81bf2b1424e849f01be03847958de48f8b148c00547bd8a1a21520ebc61b155506460c881d68a6b3c844e38dc50a6a151e0648b15036a374a29acf21138e256c2a3896b0a6a1aec35f8ec70d4e259440b880d12c2209c72c8da30b66259a29ac95b0a8e25ac4af84551f0a25643538ac1102e0e5452b85348a8f3c844e386b50d721adc4b2894312be151c14a845510891df606484b518cd18f622a8a0715260e5438e87270be617d4180843513d61dcc17a84df1416060c477458f88aa32e22a3c55d0aae258c4b085398b5e368a29accf712c20c044e440239a9633cc20a802288930a543b38d750b1e07245f987248517034c24f42338daa094c36c41fd8b6216d4566414f8eaa1be40858ede823314345c4406f8a1a0462027c4ad15c500ee5358932806b105c240402b872a23f200cc9811f2e262200bc9730bd225da005ca190a8e002c16a87c4801f08f4145400b9432151c00582d11021003611981f880170034007800b002e376c01a8893094e204c4038a190a8e00ec479802b08920a1c0ef877d00321a9c40b8a77145a302404685b9113e1f2c22a855515f60e543dc8a0b059608bc2378875052e136c477403580561124143800f001a002c01a88e7009e1f342dc81fc809f005c6ed851b113e00ac22486f1100e28642a3800f001a002c02784af094e14d43f98813072a115476a88011c4e2ae4536404f802e376c007800d001621a201dc02b08920034007800b0076239c2d985a68057005c6ed800f001a002c68b8a5b1a79005e006800f001600ec473880700de053c3de863d102e20745be86b7101e20cc28b85151bc6295c5168a77001a003c005803511ce37fc1ae81df1432151c29c86c9001e003400587cb002e2e44096877d005635ac4ea85db0f761d6c43b84e9009e111462b48779432151c29c86c9001e003400587cb002e2e440968453164a003c006800b0f961df400c802b002e14e46b586c910ee306a419c00b001a003c01d86d50c6a20ca31eca190d4e151a0a7c50d08b628642a3800d001e002c01d877d003200ac47386a7102e205455b842714d61b54682814f0c6a094c2d289d50b5e0afc3e5406f900e28642a388f300de227c1ddcd510a1d01be40388f31432151c007800d001600d4473808d0d4e207440a89f1156e01bc520844880df30c41dc877d003200ac31d8a8100de0eec28b863c9813003c006800b006a239c0fe4a19801600340078a19002e345c6048f0491c7238c2cb4c09990e0034007800b007612cc25c8c3518123d442da8dd71e1130d6007800d00163ad4604cc091bb60034007800b0966286400b88f302623e5c44f4c09895a003c005800d00763024251850b1432358a5ffc6eb1439286664685bd0f8a2864166881096ff16dc6464a1991ce003c006800b006a33843e286ed17fe20047c48a190b6e201c3e58c351bb62d245bf8dd6986b23cc0e3800f001a002c1dc8a870fca1cfc28787bd186a04c2670c5bd148130d64518ec897ff0b1c3e24b7f895221a207cc0c702f203e215fc0d9057e2dfa4f9ccaf090918f606c89f30b2e165431e8bfe91b7050c28447f1881e10542a7403781c2037c79580368937126c0b28cd88f0f02c4238412382461b52304c30119ed0e6e46d82939b2a169a028cc190db9001652b8a2d08aa33dc363846f046204a420187130dfa014439887870fe2182400280b705420a4c7bd87b8800b))) (q (q (ReplayFast.packedGroup 6 0x246c48983b90a1a3b5a580c6df149e1a162a88c350b7a398a066c6b90aa234f435b8c350b620f0c3428939130a03346338b008d0b154461a85bd0d0a246447f82df12611a1661a85b1078603346968555197634f42de8677122e246c66488f48cef0b1c16988f68aa334f461a85b10b7a0f0c6a386850d721ad465d8e6d0fbe154433b84ad147119de6ec8c91170a33522a8cd47186a16f40228ba91cfa12e42a881650ced1a1661a85b11a8e34f42de83c30dbe1ae435a832b0d0a2cec36882af09b2028c23887a5141a1c9414a8e928a03140451d4d47986a16f46a3891712b2379417288fc9a8f376c6f28d469bb7376c36f8a7a9bb737946ed86b9186a16c46f18c350b7a21226f2c6df1569378e4b1895d12860a542aa850d1cdd376e61a85bd07863a9a6ecc93912420b7c4834dd7922a0b1c4964dcd923a0b344af4d47986a1adc2de8cda9a7b34f461a85bd0d6e35ec5e086df16920b4c6a34dbd933e11544c24d95933a11544c14d7b923a115448c4d4791fe11544814d3d9a7a12dc36f86ae9a7b1b7c61a85bd1a7a1adc6a38a4f12ba358e166891a9a7b1adc61a85bd0dbe228c69e8d471a9a24cc23dc6af06560abc23d8f929a9b12a45cf4d4788b6336a69ec6df114630d42d883c3053e033435b8c350b7a34f46a0c2c7123534f622d82c712392c0661a85b107861b7c58086b50d722cec45182c9154d2c0661a85b1051e34b42de83c30d721ad459d8e6d0e3a1f7c4f58e931db231a44ba892116022612696c3c3126e0f0c61a85bd058e247a68bc2cd12c133f61638914907b116c41e4cf99266257416c891a99c324bc48b82d912b1336e48e82d31205336649a845512611f363e68932954f23e4480890911fa241c14a8aa699ab2d5c4914cb980f201dc332403b807624d2648c923122e38ac48d4c2f985e24da634c3491cf5319e4c9850d133d315e652899c986b1b7c3564c31925e2be44984c0998d21ff25eec17d0de20dda318c41904821c7c3158630976f248c2f8891e974f0e842c44a1b9436391233bc17d1ba115860be86e706560ddc33b828514ea140c59c418b8ac21ee40c58594805700ac47f4b1b89fa2c6a149c2930b4127d617e89f509a12ce61958b1f8dd21b42545c6e115152b8e52e80430dde08f60dc814903fe08f40dc8cd495bf00546964ab98b060e7c02f4685865629d43428ef1055d0f0e36f85b70d590e6e7258826817f02fc03841bd97ca0e6c0de83c31ced2a3625c8a4c94b7182c58f4a418b76010c7384a1986e20ddc12c828893eb1d143ba43839ec21caa0c9c6910d2611341c181930bc910ee21d85a7161239dc6a646538ca2194c00549cf99221b1a4e4c935125a2e0c49949c7858a257a3f1c65917b916fe0b3800a8287031c0a18482888f12dc06480fc80a316d42de85bb0d6a122c2598131178212e402889ad12e626a448289ab07721f8c2234051967612cc09884b90d72272436180510916271c73f40519676122c5e086c315260cac028885b11b2268c4cf8e690b7d01467638b3b1d46271c0288119059e241a4e4c48b178223cc4b849c78a1a3a8c42d88d91302268c4b8899f0b7e2672479c8fd0d722514473c50d160d227e67786ef0dc225ac42689b8854725e44be8973008225d2111cb470f521c9c50582a308e903060608070829f31b4539882705ee0bd40a68223029e2752449ca8d1ab9221e22a8cf508de2c9405880a919f121e6325834b0dad1f2637887c88cb71aec6c685e483532ce44aa400d8352003472741d5801607546dd865b04d121de2918cfc90d3075443c85a290770f141f7c49d0a420fba31ec3a7139e01c224dc05d0422350417f43ef8942126c24e43ad9b2637620f9c0cb09fe120a0f8c639121107b621c8cd8807300e42da8c32807300e403980cf027a32742f386bb03d907be698885e83db0c6c6e583f506020a7c0ef81ef003a07b40f886a7102e207453b8a570ee22df436488f1116a270c4be89b1134e3e344ab8afb1836115443a869f0ab2156c477822304520bd417d866d0ce6042408582530886275a0f8c9c5134a115431e41ef860207bc0f68455134a33944d341ef83de20ec672898a83db262c672898c80730abc05d80391b7a01c201cc039055e028c03980cf027a32742f383c5055a066435e86bb03e216d40f641f1833230cc0f6cbc103e607b444341ef907607b631e86a715a6205c5168cf510ed00e601c865903da0ab201cc2af0176028c03980cf027a32741d685e70bc216842d485b503a607440f8803903de002c58983ef067a0d542578bc1107621a4443c8d1112a214c4c4898b1302251c04486a690d32f0441d863d0d4e2b4c43484dd10ef2e9c4ce483b938a26347c68ad28d03196432d800a83db16840f685a88c7b27044d7880f0faa25ea306c355001507ce4e2897d1362263435389f5183507a64d3850d133504f602d8059065203147028632819f033c09e86b503d104f619582870dce29d4522813d0c1907a637481e883df074c0f78f3b001507a60f480cf06560ab40f98cdc83d307a41b4c32b055907a619586b903d1033e19580730bce1ba40678adf055a02fc4ee8a750d720da40f4c63d0d020dbc13d81e91067168c21d86608d03056471e89f68c7b0ddc1b881e91a76168a067c32b055e1ba41958073019e04e435a863d148a) (ReplayFast.packedGroup 6 0x23ca580cbd516012e260988947129e2e2460284b1183b250c4a7884d1b6a254a602c94f0262251c4a5894d1603252458089449713252c4a68945160225242588a3912ae2e7c13a4b018a1a15544f38b8909ba18ec580895697f312dc35844f589ea04c2367c4010d9d2f6e2ff819f18352ebe4a384dd08aa20ac3d48baf08dd27964ff8329180921ee5bc887b13c92ece58a89e5068f0d1c5d94b158c820d161a286d6800b28b40028cf4960303344a94a41918e323c4594a1982ea153a4f0c0731699178e0d681d10b0a178c0cb49c782ca3782216c451085a148424e48db90c212fc363420f894e127424f83c701423b4c0718483001613ec6c9820f1b660bfa3bcc45517f11b7e2458a40822300744f040c3802a1b7a038c0c300e103460888070817b02f403840bb817601c204fc09f00e1004e00980d0823b004c08e401180220472072c01101c903a600880e889b7247426e891882773e144af413988aa136c1c88ac080331aec64e86130c22182c2f381390276236c4e389d90b7600640b98c330afa18ec294cabf162a257a00cc0190a521bbc56a857d0ef221344ae4019930a00644bf45298a5228644c78901112602cc4994a19867a1de40bd83711b660d246e045298a520b244808a6b1205271e09d85bb1461236e09d85bb0272327446d8c510952027465784ff1f0632fa46dc1390d763274309860b183a353c3bcc7b50a1a271c49a428982e6242a09dc13b17b604e430a8c9d0c26182c0bd86ef0a522b34144894f1b662862294cc2d0dad0a2636b863b1a8d04ee09d8779183e2f6c09c86bb0c22182c52a86bd160104ee60f8bdb0d76185464e86130c22182c19e86ef027605ec50c413b8dde236c09d8375051201ec03b84510aa6333425685288ef3011419e8bdb193a05dc3778371027e1de2580ce4b1d5e316c5808e851256252c26e870a983f2f6c64e86130c16307637784ff096630660bd8c7e97b7182c09c8af6962b347c4ae4af795ee3a7c7684af79e4e0d0c67e4ad582e624f448582db12cd2aa64af845512b52906770849115ee3a1a424c8491aed20a60d9819682731af409c457d92c6319c54d41398c1604e4414825b148104e63098dcb0c2a32743058e650b7615f415a81390dde28624ecc9c3133626e47cb89a690533b1c41449cd97c6252a457ce0b130920a636b8c19192a18ec411c2cd12411ebe49482d3121d08e61bb823906e11d0631d8ef28c7b2f6c63745fd95aa214a233c8af1766176a05fce41017e0aba224c453084d096634e86c708ce15c211cc2590471111e2d780cf169905ce25c8a3702e509b6022877882e709b404581730262268c4c489c312f226d407584471992265a223c4dd11d222b443583b90a1a3dc44f480050f6509b604587b5011605cc4c481311346270c26e89671b423aac4da8a6b132e23a4456886b0a161444289849f01a61af44a98b2b04da192c391426d94c62cac224882480df0ee422d855d00dd05ce0b7893d193634f20b7c4b7019212140ab816f019212dc58a8c71139a06d4038839d0286017a0b7c4b70022004c2fe8e171a9606e420a863c82af03240228da902ae05bc41483a318e232f4158416f9ade2d220abc447096e2d4c0ab85fd19e603a2045c1730f5220ac3d589eb0f4a2ad460e89970b1a03ac47488ad0dde12e437089671386208c4c48e35084e27645468cef135a24940b786bf1346022c28684dd14d60d1c1d5416f8f5220ac4b389ad1a222e2c3d7870111d222b4435895315520d041828b4109ca145c38987150bb61d04136816f06c127664c48967105624f44ec830f19ee268c60f86bb1081208e55a84b90dde35141e481730f4a2adc60e899709ea032402289a31b5e03f20b9cc1d1b3e24f425c8a8d19de01144148d9f127a12e46778045151a26b44bc8c1d131238d41ca84730146040407e817301d200444114daf81a634126cfcab50dde34f260fc6bf04b63be25efc5b51a8d10ee14781a1183d06f60de8bdf087535be2588d4b0a862d4a60ec4b119de24945ea8c1c9a8f0b1c4924d45927a34f616289669a5b1bac2e04ce9867212cc6898c3d86721adc3148575187914f65b3853d145530f619c880589661ac229ec50b075e371a299c4b319dd126661e8578879312dc6774339867204c425c8cee86730f2475983390d1910e6402892c88670b3c4b543f38dde29721f4c4390932363a1e4c6bf026216d41e48e651de50f2619c81310b6a39946a28c1486730f240988cef0b6a1ab47c486bf0d6e14cc29e86ef008635bc03883e90672135a1f4c3e907e50f260988cef0b6a1ab47c486bf0d6e004c299853d0dde12b419c84d708660f22654cec7104d10de4b382cf12150fce21b8f3507e519861e285a0886f10dc3308ca900ee3cb2131c4ad131d076e13181da99931bbc5a44c3591f20b7c4894c3180f205d42918d9e981739d44b54ba9975223ec79988f697532ea416f82db12292ea649682e512212c0647b8acd11f12a9e49e8c31126d1cae4848ce9120d1b7e2dd8df48d1b3514605892c8d0b16ec6288a408aa316ec027447b87be36ba1e1c2910e5503366f28551186a16c406683c3130a241c23d82cf12c50f0e066868508f630d42de868d0d7230d42d883c30d6a34f435b85bd16022a9a23dc6df08f52a9e59d8ba916760b4c5534ba9923a)) (q (ReplayFast.packedGroup 6 0x12bc53b8a2d126224bc47b8afb1942079466744739056206423986a7095a24fa239c4730963223c49f447392220b34643892c857b2d1c3d4857108e607960548cd683c72b34496409381261f7c29e409394ee295c2b886c707123e02002c4dd000900a60498efd0d8600a41688f388053024c77e8029059e284205bc08f1d8900a60148a43108212c46da40298d8607947c881e30262179c05b8519096600a435541e581263bfc53540b78dd62102049c6c301263ce45d986c301263ce450f81e302623e4426e82a1016e2c8c5ea8a4313ce0792150c6c301263ce40f182a102623e442868bd514850a86361884101262ebc79c40f9857a1ee205bc1e31365024e53c88410de2024c50f80f9156601741428cdd1b9602da07cc5e71082078c378817d0a16024c50f84b50d4a0a8436a863501f2154c6398d9281f312d4378844f089a170c0228693050a09fc02f800b02ca03e2150c8410de205f42858a7114d902de1658a20812702dc07580930a16210437886a503c6179c046851f0a3a002c13f8ad90d2502de0be80eb10821bc435281e30bce024c04680b700ba0a143328693083618d44ed8bb6816f03ac04981e30d4e205455b881d13e2205c56188410a76153c2a6844f095e017c52188711c5a047c229844901b6294a049c1e50d86078c353881714ae28b459d8ac31f2233dc26e845519ea2114560812901260a841ca80b7135623743978f629567364c64541e38d86078c57e8f3883c7078c1688efc83c7210460281e30bce1bc40ba8ab3050e1a6c22782cb06ee372c5104c0583c621042f38a88978711541ca8d0a83c71b0c42085b303c52ede4a885f112991f1629087c48ccb1a4c2188664936726a42f889b296472bf45d981311b2a1b0c7c88a1f164628444d48b3b135617e446e885f11422f5452181e50772137406b87d707061ecc14b8a2d110d2ece3618841175f12cc6c881e2971313ec5d04b238d4a26a43618f39164604c47c88b3b143e21047118e250dda079408c8b4913212c8e42086eb11452a26378880d1a0e2a2257ecf8910812ace36181e2952b1bc4290852315132034005827f0d2529e616b8a108f5f0a5c7bc41ed8942127407081ec806f0f141e3803683c7078c5db87af05aa3ce2529c5f10c0e239443d89b281b7145c06d4a43932a17c44c847af94861ebc72686ed1569287e4c385f1130507964bb85f112e5078e4948e1b1252290c3d78e4d05aa3ce40ab86ed1f1226345a489b912fa266c1dc89b11f1a079454481e103c629e461341e58fbe1f9453b8795143e07941ea4a439b362edc68b8bb70be238e2510cead126d1ebe3d78bb705a6284648485f1120905763788dcb06e20dbc0bd828500bd047608e815d00210476050815d023923ce4c38d5d1341231625383c709392176389807f034615e2247ca950c92123a423c5af01191c163248a2084eb12d4244408f8a26023a0d7c17d0de229b2027c85d0e0a06bc4a38275128a16b44a68395108e254c027869d08aa2bb44794705835e251c13a885d128a16b44a68395108e254c027846f0f5627ac7ab87d50e09217635686ef156623e41678942908f3e2413a47bd896628423a0c4b314a506be13a853312261d0447c81af05be24aa3a0cc9b128609d41e48913035e0b6449541af84ea06bc1e481568427364c24441af84ea12cc6438cef1091065e28c8d930d8206bc1098196809f1d04377894304ea013c4a384b319de3a023a0c04f18f6251a216c40f08591c1635a8956809f1d0413a8465128a013c3778bd51c622c5c4a6870512ae1ad419589510aae2a4a382c04f0dde09d43a08b171f1211945ea8e3112a61374656894b0d7625344a289511eae155c4f58a93105a2f0a027c2751f12254c38287bd129a16b402789571d8e13744a586bb104e25423dec2750e0a12b46778913128625147c48953072a211c13a84ad19de244c4a18f890f7a254a423c95710ba13744a886bb12951c1613a87411f121c1467785b514ba12e43708ae312ae13744a586bb18791c164a2894304ea244c3828a8d14851c164898949128609d47c48953108e2314444894d15fa1b844ab84e709ca32b45378b2313d62df45ed87050e2a19041a389d4964720b46888bb295fb244c55a8a4385ca23e2479c9570d6e252a3a0c27512561d042da8913186a330416c89428f7b217435a89508e831d0425c8dc08e8324ac52988f284eb09d43a081311296290c3de8948948709d42568c1c84eb25143a089470262252c22a8275129e290c4a980cd0b6e255c26e8a551866252475088f900860ee424987b30f6e28b44f88b3715fa0e244958e911d4a2544489855d1609290e4a78bd512921d040988f97129528762db8a0e8e83287449587411226055c16988f8943b1d0475b48f3858a250a3a0c8f30dd623cc4a789530dde1d02479c2750b76287213ac27511e612cc3758d151226253c4a688f31486252413a80cd12ae15544a283b9160a1f7c3f28a770e7e143c4a5851907121aec32f8950960306645914a4391e612a46da8275929e09d44ab894f12a618ec4798ce3096628e2479c94f0262252c5c4894d128e23e442388c511123d9447980cd1602255c4a184dd175e1b1c5c58d110c0a1c5465888551de6144c52148f392a609d431d89571de625344a384550aaa2f5419589491526) (ReplayFast.packedGroup 6 0x26fc751803f025e354c14482bd124633bc2568ae3182e30f479784dd03350af601f8e65182a0b940f84289825e354c31c81f1014a26fc615828909ba268435f82db182a0af461e82df12450af63778bc51ded0a26615812f1aa607c431c80a5137e3a8c01f82db182a1bbc58b86b3182e12b4797412f807e2012052c6e10d6e066c0528c150c7204bc01f8cd2814b340c01fc0a5057a00fc1608c150dc6228c18381f105110c1e75182bd007e02941608c150b6a0c1c31c86e311463352183cea30b6a0c1a160cea30b6a0b0431c8289060f0b4c49242c19d460af401f80a50d6e066c2d6800f132a143435c8b41009d0af605286b703363a8c2d6845508b6354c1ac8639014a1adc0cd8ea30b5a11546a9845b001e265a0cdc9a30c72268201fc03f014a1ae414a804e807f00fc75185b51246066c5ab403f9aa63a8c2d68c170b6a029435b86390aae21ac4748289134624944bc87b9140600fc1ca878f0bea17cc21a841f09be0c1a0cdc0a502db1b8455a412f97062652082c1a11229029675185ad014a305c08286291c9a18e44bc812f10a20e542ba8988825f1f643ca80a5020a18e409789971d4616d44928979051200fc2d68c170c5215d428d8d671aa60ebc614412f820a18e4052812f0d7e254a097c1050c720a244bc8ea30b6a249401f80a50b5a305c7898e4d0c5215d4245863911d222b42ab8d531c6a0e5437b88510ef61f644f5829b0e0e1e544168b250fa61b241bd8110820b3a8c2d680a5182e393431485b5137626fc4bb89230c8218fc2ba8d530d7e0e540278105121203f44ca8f2f09ca139c6608965175a2d0424c8517033e3b12082c6bf009e25dc1ca892311ca219c454803f016e2654256851b1ace0ebc1ea878f190e14f205bc3951ae6114c27284e7016e20ac5a382bd17b61c4a05bcca118be119a052cea30b5a029405b89bf135626ec4d08bd5190e12cc6a984dd1e5d02de78980a51d4616b47268c170c7225e44d1810513d620b436384dd016d04164288395016f321c2598988814b3a8c2d685b5016e3c4c60a8ea30b5a305c2da80b70aae393416088ad10d623a41448979124a268c3238645068e20ac4178b471ac22144588808f042a066c0cf838d0e461c4c004831309c605b408280a5025d0d1e474886b115a1b1c68884e309c2085438942c19d4616b42da8639016f305c72689bb137e248c4d089650c7e190405b86c71a2223cc27184e1001e3b141a38994816f26ec4bb882b105a20945a38abb16fa1e041608445079a15c42bc819f09a6138c05b44d38ab21a7447288671152023c76286ff13aa1e7461283e5020a13421e6c977072a0f344c38be106b3003c4ca4357859a258a198c4ad1ace12842918d8a851b18e458c4269865608e41564215811e176c6598ca683eb0ac40dd8a67055d000e05c80031ce5065e5d88331032d078602f81bb0559065e5d881bb05662ec40dd850714be11fc2c4417f80ba189446f41558a1a2d7203ecf270dad003e07e84ad001e29ec03e852f09f613fc5008dc718f23214242407d801e29ec37780fd1a7232fc03e8381074e016c4698ed3140232bc675850b1bba05547a68ee682ab03f40078a7b0dde2ea203ec0fd197e12b46b384a10a46365a007c4ad0d5e12b407e800f1ace1284291852f1b2e32fa007c4ad0d6212b407e817f1bd21214240851909f6363425681f3140204746c98c870086366403c807706b2065c2e083cb02aa06d400a81dd03ea3c04331800f00fa17920cbcd930dc20f142cf80710936065a0bfc6e1095a321c07e8c850702017427d840f082e32fc2ba807102fe142c29085230796002c2da859b0b3e0a340f0821514e209a20f0c35703aa1b020bfc4ad03e6321c500817f199903f625688710d5e03f46a58cf30192150c29784fb1c0e32146e340fd98a212b4664817301fa159c5b58a8d03c23bcc31d882317e9078654684ad16d61abc370817302621af43e0814f9d46053c55f813a829f3aac78883431e322d6472f40fd895a1abc3708cc901fa1af4269814f10e231442da80fd199205cc75381e112b60d0c35e89f883c31afc0f084dd1f16209c35e89a083c317ec35f86c710562d1c3d481e112b22aa41ca8c1b160211d20f0c343104e1af4354414f81fa12b435786e11992302c1a186d70d7a3a8a07ec04f01fa12b435786e118a2170414a8ecb026233240b98c0b05460d04355830503c21b5c31d89a9114a218c470899f0a760e542fd855b0ab220943da84990ede053a355c4ad113d07861a086d70c7626a4457839515d903f662885b5008a12b435786e1009e33240b986ab12c2256448a896b0bf603f44b5882b0d8e276c09d86bb182903f64ad8395168e1ea43b58c1b0ae2078434e8d7501a629f407e813b16791aae2da86e1009e05cc24582cd123e245c41f88bd110224a448c8f470d56337c1ca8b41165620ac0a6863f0c822d1c4ea87291b7e15c2438c8710dc22d22438c8411462332443885b50cf20b1460548719d3e375a420ca31095a2dac53d86ef0b5a2bda40cc527009d1eb61338bbe8d5717ec5c3453b933e261429d89628b8705d400543c38f5a0f0a29eca5714ee2e1c7ae895a8a77137453144b19e92261a239c4dd110d079649b893d0bf611cc3d181e5190e12c20f2c9370bf623044428843095a24fc3538817094e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b2c202822f01161c4c14886630f722fdc61f410f94ae231c18486cb080a000c117801f01161c5c05a88b10522166c354810f0f71049e05a818713821dc418486c305220a7c176811f024e0bdc378817d067a3baa087c00314ae231c11783090d961014045801f0e361d6438b874b0dfa1cf43b88291034e2c8476f8099021e019c0a587d8814f02d416582c9121902560be8bdd089a10c434c8bcb00a619d2001c08b030e295c18486cb118e10143b082910552007400185670256029c69780950ee21ee41a485d31165029e52b82910ee215aa04ac76105220c241548a570d9604ac463808b0ee211a404a80a7044e311417d814b098a043c39d872f0475029e04a84690256101400e86fd0e6208ea001c76105220c241548a570d9604ac00e800308d20254053823b859202e20c6cb430b31029e52b83090d96231c202808b0ee20a4439687310e721bf41138c4505f60d34262810e80071d8414883090552295c365812b118e101400e80b501161ee400182e3014e22c44d78cd71c51000e1488a57118e00a42e4876106120aa405a829f00063a6c4d7400394ae0c24365812b118e101400e808b0ee20a441cc835f0dfa1c6c39e87310eb2000c76f84dd09b5061e05a808b0ee21d8452b83090522231c3658bc7165210140c68465047612f427181870552007405187150dfa1c6c398875900060b8c4588729133229bc6218a6a830f08ec3b88a5706122f1c59486cb118e101404584e3003e1c6c3ac87d3098a1d3414887b9058e061a11dc34b053e295c05a88c70bce17ec18486cb031a11942028b29178e022c3b88761052221bc4d289af1c8e211c2c28199055204ac37e871b0e621d6411d418d94ae022c05a875710de262c65087530e722d143e083090d96231c3b8876105220b1c3f5818d05511d5e3e0834b94ae231c2fd8b2906122f1c365877106960b1c3f581271caa1f4c0c18cf10ead1fae00f8a57118e17ec18486cb080a2ca45e3808b0ee20a4437e871b0b361cf43a687590f72069c3e9809903063b8a26dca57168a0c2436588c70ee20a4423480af0f72043c0a584da8697295c18486cb118e10145948bc701161dc43b0829105520b8c00e812b0dfa1c6c39e87310eb2000c0c6c469015e1ee426d834b069a063468044db916638ec26d818c8f83295c18480b50d96231c2028b29178e022c3b88761052212f467b84e3101e214c44a86fd0e361c5c3988759058e1aa415482e300051aa652b83090d96138c463840501161dc414886a90f811f6664f88b28fa70c2414882f71caa093464f47c18b361ee2394c4d9197e203a331c08b14ae0c2446386cb09c63d8c202808b0ee20c2414886630d521ee2331c5650bf2198a383c98309ba267237bc4af17311bb6458886f13ad1aae2dc8d488cc71dc45f485d30cc51aa62628bf303063952331c8a705f5166e1178ddf030d02d62cd86ef18f602d22cdc663016a12cc1628a5712ce231c2fd859b12c1198e162866319fa0a7c215868c8cc702d437584b31b22228c302464589662872302c29f0cee17c616488f48ad70d2462244db80ce043a11dc2c9000502d611d80b50262295c26d8adb0dde1ab42d88bde89b708ec37780b502622c5c14f84db0b6216d470e44db8dde2c5c619846b8592241211dc0b5058a04c452b83091f12259c5e386bb12c902d61628a570d8602d409d8b5a816b295c23584db0dde0c2458b856b15b622ac52b8309131208ec43588ad09ba02d22b5ca5719ee260a26dc6ef14ae136c6198b170b62267456d89a289b7240c16f8a5d123911ae162846b09b626744cf895f0ad60b24481456b986616dc5fd44db88d60b1414f82ed09b6256c4c1856b0b6e30cc6ab456b857a3a5a26dca57061233da235ca5706121b0c2358863130a22944cf88af1b7a02d636685f10c0a181c04587710ec20c24148889b06be15642b588a71dbe02d46bf446b858a0c2414880410aaa1ee45e08aa9047626044d1846b1af612b46c8446b8ec229dc0d0846b055108ee52b845513122d6c376845517821dc418486c305220a7c17684c5095a0bdc6c8833d09b608ec16f88fe8b8316f45ff408b8aea022c46882cb11da1704474808b11a20b2c4768a57118e17ec46e82c7059222f479888b88b831bb445182c91171167e2fd852e8b0316cc6a4408b94ae2d6c232876109ba236416588ed0262160405180b3117212e404588dd143a166e5b58acc8117295c14f808b117a0b6413688c8811716d42158c33011617ec3d1458188ca04c4032806300c2012c023804906120a4415482c9117212e45268ec3034222f42da8c330aeb0b1446441878ad6061a2a1c27f0de205f45ee837500a6359229ec05d00b2142229dc47f08f207d2297c6a7144619ca283c6d10b02032c52f44d38ab60a6c3924467847e04fc02f402798ae24140138990883f18145198dac87ef01044d343e598ae319c2868f77134d0f3626685fb0d8e20ac3d486d50db208cc31f814b13aa1e641e683f7071e0f921e6caed08ea024461243598fd625fa1a3c92505a6242a189c0c903e9056e227815a860f05d4409415b89f6056a11dc17d06ea0dc4704823b00be04fc13642c1959a013a15ec6ef17890a2646b8c4e833725bc4cd897f0faa2642097c6e10d590296052803f02e6399421b40a5807e1ac425c8639014a) (ReplayFast.packedGroup 6 0x229464984b3111a33bc0c9408781de22640168033112a0b6c04388a085b7021445282db151a21f216dc085114a03ac02182dd0b5a2c5c37586ef111a0b9416d8881047a221216ec8a101de226444a802d0066021e1ca83d50f1a2adc043419385ca2202077c4ad0d5e1bac37784ad111a03bc44080fd05ca21f2077c08519de2292042c0850aaa0b74450408595220b7445087e50f2a021444c819301de00b40198891149e30a444a42dd81de021444c8193169221f45e282d31101064e45882dd032622b216ec58d006200cc16582d105aa2214446888101e222845868a8681df03bc45882dd03272c340c942dd85ba1bc445640f183720a1c2dc8e4103fe07dc1988e051036010c0788aa0866316e40dc832913fd0b7644680ef03430b444584193806200cc67f40ef81de1bac45640ef81de2284020863b116a1b8c35c888d1656222209dc5b7147d03be07788810dde0b3444640ef810a22642c680ef0d0a2212077c085113216ec1628a55111902362dd8a5080331bac00c8e9114b61af40c94085811a227422d80850b1a00c4016802f006603bc458850d092e1edc3c989f1150e16542cb88a10aba18d445480190b060e2431d88ad0dd61a4422083d31121023604688b101df2244018802f00661a9c40e881513e22adc2ca869d16e10236042858d006200b401981310a320e2404688ad0c76165c3f28795195502365ff8130810b16340188033010a22c409d88a10aaa2a1c3ef87e514ee1cfc0438895011a03bc44e408d806600c409d88a1150e1f9439f802f011904ee04288b10b6e22b4018802f006618ec2cb87e50e7e021c44a857b113a023622d8b8e810f122c2f740858b1a1a94046889d08b635446324083852e3a72040c4cd05e21b62032c9a3019a2692031c13b09ba0186167890280970d0c78e8f4f12c1012629486bf1de5011e2c3838113f900e646681a111b200e44768085026214641c48c8301460b7425088d500c2018c0248065008e012c59780810106021c1dc83d10f2e1cdc06b80ec83430b74075833111e20184031804900ca011c0258085165e128446a803911da068445e850d09b612cc46888cd008613741dc89e713d223740598ea51181136e01c88ed09ea136c50788e889eb00e447681a1117a16f42a042dd810a00e447681a1117a22e416e813111b210ac2a042dd85ba00e447684f509b61bac47444f585ba00e447684b7034222f468a854085bb00e447684b7034222f419888f100c2018c0248065008e012c0428b2f09ea1acc68a85bb05b913d601c88ed0dde021401c88ed11b213d42ba88c08a8323a426dc4a111aa0184031804900ca011c02580851f2e2cba198c03911da033447484a111aa021419844a1894200e4476806100c6012403280470096021459781a1117a1b8437584ad11e223a45b580411d85128601c8a7b11d90b76761804111d1021601c88ed034222f426d88c11f1223a42da86b1094223c4042806500c601840258047010e012425c8ae31d8617ec16e88030ce5136e16288c9034222f401c88ed0b6a0b2461988b88943068445e803911da16d409744698c3628ec58d44099e862aca1afc4fb19450d3606383ac8073068445e82cb05ae0b4446088b9119205f401c82870de206bc5ee834b867a372c22782e7148e153a173c41916d21b5a01cc1a1117a23a4032806300c2012c02380490c7a18e431d88e511c21ad401c88f102920d7c76142a18c4a2ce2125c6f1050e205c52b86d70daa0cf4536815d06de05d418086530d920a840f3c5b9151d06860d082e711aa092c47481e706632334030806300920194023804b165e0ee404080870c7631bc68f87fd11b22e6c098851907120f4a173c24b11d20184031804900ca011c02581e7165e2f5442688c884970b3446488cf00c2018c0248065008e012c0f38b2f1d8615540e382cd119223345ea88d504960ee455e878c844f0f1419841e783420124032804b00c6011c03082271d8a079c761855705ce06640428087069616c447480a50bd23024337434b86961ab20f3c2e70332089c0428081010e233416a88ed0b5a102447480a5069a079c0e185a7075e3084637434b86961bbc464440985aa3e24476434d8ea231ba173c2e7058e2302173c2b105ce0b4c45c42e7844e0b9c476804900ca012c031804700c23b14042808701923e2446688d111d2029433887fd168e2be446e85ad1a7d0b9e024804b00c2018c032804708123b0c11382e711e23b141a683010559102617388f1009201940258063008e01841138ec51a7e021404385ab11d217ac29742e785ce0ab419588c8869b222c3534227844e0d3473281a086bf0214043859e869b23241a682e711d90d36464822706970b9435884b911710bee3058c4d0c9e1aec2f284091b1a2ff2113c6b511e20684024804b00c2018c0328047044e3b0c04280870b6223a42fd86730ffa2e6c17d82dd919a12cc16e42fb990e0b34464423b878a16a424e89c70941089e2d681a185aa23b20c3c24904ed04ae3648a0904b20c3418584d311dd049e0ba85410ca63912087c28100bd02d6315861f1dd9000e05a80031a85029e2768c8a811712d42578ef4800702d40c382cb1162029c001801f01161dc452b8309118e1b2c1178405024e0d244598183021e068469785d30006007c52b88c70612)) (q (ReplayFast.packedGroup 6 0xfc39d8062807f018c06686a500ca07ec4c080f5133a1b8c51c8d030d6a29744d0803f133e25c42f48d1904c5018e1fb899f07e6269c0fd812f130208f403143f7934e03d44ce80410b3907ee07a899d096631ec37586e107ee268a097c12f13021704215812f130203d44ce89a3096607ea215c12f18f62602097c12f120612e451b812f120610ac4d184b901ea26741fbc9a7008233bc4cf423d8856268c25c80f5133a2ad40fdccef0dc20fdc4cf412f83f624d411e89a70dc204bc357805104c508f64b8823d0b3b268c3758baa847b08f407a899d095a35cc4c7423d81ea26746898cef13462bbc4cf41fb816603d44ce86a512e22e4c3d589eb03f6269c0328af918d507ee3d4882b03f63acc578895e83f703d44ce8b95134503d62ce81fb0dde257a061c0c303722dac11e804301ea0ac20fdc59d03f61bac4d141fb8b7607ec31d8a8d133d16ee1ae8f8683f707ec48e82e5120507ee1ae85bb0e7e030c16289350372096c021823d1f1207ea11ec1b90b7608f40fd473f9e62018239dc95f0d4a2134032459d978a2ad466d42fb8b560bea246c48d074601d20ecc2350bca16740ec473794762c7a23dc205040611ea0eec07900ee0f2c00a81dc8e6b37b465747159a3e24ca25bc4b7062514160388482897f0cac06786d10a0a01d2210c0c903720ac21fcc0cb198e017a120c2fd044a0bda0dfc241002a06fa000c0010c76108436a4001959e000456587ec80031c54514815305c21e741d3863b10c2274c000882b16860adc43240018d921b1c096822507f212fc0fa800107c51c562ae863b104e092412687151e051cc635d86db814a1b6a397c1ab15451ca609683d48e4726f4165893a8e3700a436346db8db626f238cc0c10e491c5e2fc85f703411c5678787fa8e271a2c24f46ff80120cd237eca811db909b60ef899f130a264c457870b120e05f425c826d0f4a2adc68280d31ba109b60ef89b9130a267c67a80a304d91bee3df882b099a132c5b2859e879b0f340d0422f872a282c2b8822f0b351be63ef8a571716023c37ac2e3034115f60b9857d0c7621345e0895d12be24544ac850d020b071c1dc88e2807700ec1478bc10aaa1c943e886d906b20b140828a0a89f3266c78e84f88be317c448846ed81061ed21f2cf1114d6267a095c925123624747cb892081070f9423b402d805a020a01cc03902551ace01c86ec8d5300e47084005805a00e4002466f80722172331c02d007233b205bc039005a02da10ac02d0072085223dc039005a11ea31ec039005a21ea03fc03900fd187e01c802d100117be01680391ef911ce016803908e5044601680390221048e01680390245176e01680391989167e01c8daa824300b401c81208b3700e44774597807232822bac0390df509be016803904dd0c6601c831887fb00e401683fc85f300e401682f88ad700b401c88a68a8300b401c8cb2811300e4016808888af00e422b43ab805a00e41d5453b805a00e45c64519805a2b4227ac039005a208226dc03916a1128601c879e892f00b46114493805a2fda23cc02d18490f5e016803918850f5601c8c3e87a700b437c4009805a00221e6c02d0de90e9e016803913a90cd601680390e450b8e01c802d0bb50b8601680390dfd0b7601680390e3101a6016803900d10b6e01c86fc85b300e438b41f580721c520d0c0390e25064e01c89ee82e3316c027416b926e258416c891e828b0d5c49040ed9b261f2c69440d19b2632fa060c29512a9029e0b880e101f5021e05d80858d1603ea019c167173100c601c802d09ba11542fd89cf0d8e20943c08acf079900be68282b914d500b604388b1010a229401681a1111a00c4060888500e60b72016c891010e22c4018802d005e00cc05388990d4e207440a8793156e0f54249838908b6227406884b505ae21f2068c3350061029e04388b1112200c425380a715920342053c0a70062021c45882db116a030444284d91b2603b45c888a081db06ec29d858881a300c401680331d2a1202060c087059622c2053c8ad0342223444886f1010e22c4018802d005e00cc06088990d4e207440a881f0f262adc39a83d707aa124c24a84410712116c285889d09da121c053854f014621f40b580ec8183068444680c10de200c404288a5094e03440ba85230a9a0d7c24f849d1b2613fc0708163078a0a141b983a701c6372c469848481df148446240d1810a22940d0888d151216cc07788808183021445285ab032600c42c183a118062c0c0d0888d010e22c4544817503ea017c0a280c101a2374c6e5887d05c622120a2c1ad03662204170888481a30304068814485c3021c17088b083eb068444681750de20a1411f8376832700c404288a50b56160c23f8479034222340188087116207d444282e105c622040c9887c85b7021c45882db05bb0b5444042db810e22c416d887d05ba0b2c44242dd806206844468df11e1a1adc44c888910da227216dc08705ae22c20d0c087034100c616d8087116200c4168888c8063225440e8793102a224416e88a10ece00c216ec02d006630a216dc0870d4e22c20c9c085114a16cc04388b1059622140dc89e4806303bc4408087116200c40178d75059622245e4888481df021c16a88b0810f2244077887d010e02144528c9b111a0f2444082d902ae2212077c087010a) (ReplayFast.packedGroup 6 0xcf450d408186021bac35e83ed009e05ec0a0808106ee142c3478ccc816f1bac55a8bab109102ce2a2844f1d1902a601f84dd08aa11945a387a915762abc238846f004e00ac2b48607015202c439382970bb5020e26e845508ca3574449882b168e1ea455d846f004e00ac1c78397072a02a4058891709ea25d203ec00b089a148426a4065872a214201dc03b0dde2ad401d86ef01661b0c032807d14ba3b6c164867880fb0194059860508ca01f42298cd912661afc0f2804e80fb23dc497893d126e17ec48888430faa137401f86bf009e079463687cd14de02da032c03b0166070433b85f08077053c03286eb02da0194375803b0166119425c88111a2a04c40a2816b007e155422a84dd03d21b2c670882b072a088a032c0b30d862b5434684b901fa019435f803f05be33bc3764065816600ec34680fd09721b0c23282c119de2154098808280771a34059893700762b542fd8f27125a24bc42180eb01fa24cc4e48d7314de1afc27384e5009e046c3d18b2b1682337c41886410a2e0484380826f06c100ee793892d125e02cc49b884308ca1bac03e81710972204468a813112722dcc488803f13a22a0c324803b09ba107c37c8065160905c6375814f02db1abc25682f30d7600fa0a7c14f02da24b479380f310220cdc55f416d829e05b407e80a5009105b60a784b9016600a423286eb102234540988b3b1d6205ac01f828f1405053e232814f05e600fc09886bf0672013c2928acd03fa32320a7c0b308ca12b46da814f09ba00fc35f83391031053e2328ad51cae20ac5a3814f154e24ea0a7cad51cae20ac5a380a50dae3c641628f58816706f42568b6b037a12b452681bd095a1b0c23280b3007e287407e81710d7a029477d850b093e13741a3814f0dde05b461884f71b16039422085490a7a2b9c75e88de82db0d1c22a8d89051e17ac0b6872a8297137422a87bf1056052c36341bd96fe02cc01f825b037a0c3a12dc2bd04b60bca0dec0b308ca06f4136430f92360b1c499426d84da05cc76e426d807e0c3c7cb84650d86248413683e4861f3e5c49c40b388ca04c4059830f0d7e013c2d681bd147e149a0dec5ad037902ce2d68a5501650c3e23281311f121afc15e86bb014a3bca179c43905e624045c188fa85e71374162870b12b90b7e26e84551cae20ac3d4801d19f205ac14dc50d00610076010801d08e9052e11884cd024a132c1fd86d90daa08cc040814b0b9a108c02786bd1d89097605286d483d30c3c67e41c5838a314c239416d85a6248a00bc01700aa033435a8051814a2afa00bc0550d7201543708a7b00aa013c12e801700a205b40f4846b126d07a635b803f019a1ad4052816d057a07a43e6429195761b7a059c2bd0b5a1d040de4051990e39945ea8051190e1b8406682bd04d214fc0bd8a5f167101460b6890513220b4c028891e802f1adc01f86b5002e324c5ea832b1782159c059896f18262a4c4bf40b3819a02940f4804e802f1b8463d86b7009e1b8400b8931052202cc53d8bc081671ad44c38557019a262437087850f7224643ef8a5d0d5e12b425840178d6e00fc35a816d019a115400b88f71212242c01582911c19005e35b803f0ace033435a80a5016625e44978977002e0a442ab884f08aa1c743f7829a81671adc01f84550ace033435a80a50dc20e5416f8a5d16760bcc05983c285bf1adc01f80cd0d6a02940b68c5505e60a4416f89230bd2281a179c4550ace210c49d8c2f16622a9c50387090fa20a74058828c84bb1adc0b6804f0dc209744b08bc510910a6e2eb85d907be0f841ee8205040e080c17987250f4a0a6c0fa84df0f0d0a6e1eb829a85e70a7417983d305371b7428983a6851b1fa439285d70bb20a6c1f083dd0751097635a8965019a029401f816d11f6212c4b389590ace17a42ab825d1552256c7ac87090fa202a405887e9051a27ec1f083dd040e0ea610183cc84bb1ad44b285570ace03340b688fb001e257422d88e683d3143459f413b8fd21c94263828c82471ecc5168b3708e20e3c091405587e612e448783a900aa0fcc09d84ad03d2269c35d833883d3266c2da8e6504b901561f98055027626344d889b90262155401f8455095a266c37981e907922d7c759880a87e70fdc1f9813b1f121ac421589a7086603f408a443382761afc02782951f121aec4ef442b897a0fcc1fb8f89190e03f427c43f787ee24a46898c8715c90fde0ef80550d5e34b435843f3921e321c21943c9807e09765c1896a82770974487813b07530b4c494413b8b8201540078c930276266a12ec055136209741e489b90aaa2fe42de8c0112fa03f44cd89d9169e292212ecc9b02ae34aa09dc9c31e3a29ac63189a681e7029436b405581e6243c02a843281e72a3402a89b91e3a03cc02a813b04ba04c427c425d8d76191409d89d880ab0154649898c80ab097473285b7180225f44dc82bd125204ec37983a903d2266c79180550f6d0ea61d4857b0e810ea6098825d8b5a399209dc13b095a29344dc84ad190e0ea20cac25d03290c1e30e8e1884c70e5451a8c1a847b1d541d341fb8bd61fb441588da825f2e1c66f882b09921c9a07ac2d112cd00fe07a86ef156a00fc66d40f5807e3732032c3af153a359a031ce45089a113c183800a80c318fc1d3403f80ca16d401f895f00c62a2c0304065933e))) (q (q (ReplayFast.packedGroup 6 0x23401d81170aa203f201dc0110d7e00e402886bd0075023600886bf0072014435e808d0077005c2568019143a261c4c28e33123226246db803b0a55023600880510aa21a1402a801904b5004600880150742023425b8f3101662f92046c011074212a441b84850efe30dc5348d928023014404680110d0a055c04e80e500f205941e58dc6813b12a44e54011811a12a40288011013a32bc39a80e48023023405081b11e2a084400880511e62076c17f82430b0a02ce2db88408143028425483ac8143023402884a900b220dc657873501ca027e06380d0811b12a404f8ed3090613fc04f8ed31712017c1818051011a1ae402a80a1003a1492050c6ef149d027e25480511395004625480510022027c05089f2802304cc35f811d00220584500405180a212cc52686bf0d7a01443de80a5016609bc13080390e2a00e414786d51a3e315c60989951236265c09d8a12816702cc113c6bf007102ce0288c930f7a1af477384bd0a16014464987bd0d7a0294259826f02ae14a436b8227140223146e3833d03e6003c50283ad0b5a0c8c24d80b284df14cc028c05104db006400b405184da256c1a186bf00a216c451f83590db10146136895b0d7a0142136cbd504d904ee09d87d084db1afc35e89871f1226241ac8ace826f12b4535897e806b106401a4133826604dc5d042618f7a003a12dc01d126102e605c82a88497013c4aa423987c20f741e642238d3a15b456941fd8a82276a0f4c4a7075907061dc803f85c61c341fe4039807e269401c81c083cf017402d84b50759079637887210e6d053e14381e6821f1ba451d87f306de05ec0874039807e269401c814e838b0d4c306416b850e0dba01cc03902d506f60518f3c82d7269c1b489a702d606644ce86b5134200fc4d282bf007e26942b081bc82d71ba41958369037606e42818123167205ec30d82388247017c28182a0807300fc4d2816b00722604091895f038a2474175890302fa12d40228b52838b05ac01c8981007e269416b8547120505c65308504827b0aac241412182fa12d41af8b531b96389c022403982d600fc4d282d105ae0b544af8903123a05f409089a31c4e0cc46e5899d089e00e2090c03f134a25c4353881714ee04f44ce83950bf604842bc413d8cce00fc4d282d112be0b5c481817d02d60b5448e817108ca1b0c0dc81c5133e2ddc2d78149008e04f464e84170b4234ec7b741c582e227320cdcc6d05c6165a01cc91d050e1bc40b8894b02d60a7c01f89a510b61a9c40b881514ee28b452b819b0d321a5c4b885b30bce087401c899e833718d4125417182d600fc4d28171033626745e481c185a2257a0cdc03f134a066c0dec2d71205066e0b58171007e2694168895f12e205f418d8e270d4e268c40b85fb024229dc60d417383ea1e820b8c03f134a0b5448e416d8aaa123c31e416b807e26940a7c2cb1269052e2b982a50d9105161438bdc825304a418c4123807e0b444d241218bf629dc52b8a2d03321b24667830101460a9c15a8934823716142f085a081fb006402a40e3901a361a06acacd1221030e4f084211b8902de143836f148a35240ac880c81630ba430040a9889a113c37881811b9629140ac817b11d63dca041c2851025020606289fe809705f427e84b506be0cb46e4848280930db4344837080772d0c0fd8efa803b0b1467e82c5003a12cc14f86c31a26302c798868c804f003c23b401d80320b144ad4019803211940248cc10dde2f540138bc5162e04c4095803f1782137401d882b105a1ea455d8b4316fa0074025850d0dbd012e4cb899312de240431d81c48077119402486ef004e2c5c098803f09ba2f5400c8cf70076265c4c98b630c76265436b83490d7a013a01dc46500922f543778027162e04c45e0803f19821434148814a804f012400c804b135a009c35f86bb1ca2013a013c03b17aa26442298cc110be0d7414f8465007e315c38380270f7e20ac64c84cb19ee29ac178859e804f2aec013404b807601245ea8cc100321194025803f1782137404080a50b92020c41587a9003a37f41ca8979053625ba041c4dd19ee357418085fb121625e44cb839515261434237855502461e9406a83aa810313740408d5d0bf6347c4cb408190561ea46fe8d1f112d012e00c8082809300640548019009203f425680810d861154025882b105a1ea45be80b712e625844d689051f1e2c9405880c319de26a43f08cb1011e2c541398ec281872584172891e816f137422a8019016e25643ea8966816f006422a84dd016e33bc06188fd05ca245a061c4dd174502de36187030545012e26e801901021c6c35e8b0e8093020405b80c30096006435287310091012e25c80190d86012c23b895d19de358a025c03f09ba1b0c02540c3816e02043618465018600fc5e084dd0336012e286804b0db1030e04086bb19d2212205bc01902e610da040c03b0102119400c80c3151a2122059ca0501c637744fb826105fd02a601f80838d7e1aec02780a513b5020601d84650032030c098808101fa15f2040c019007611940618848803311947c48131007e020450e88cf0b6e12b4024863500323c7c2868deb18cd0206232803b1f1204c401f84dd08aa1bac55a8bab016e1ab45cf8bd50106179c01480a90f7e20ac67b830101660abc0408d1a81670174142815d0166) (ReplayFast.packedGroup 6 0x56e16483f901c9053e25a80d50de20b4c0a78160817f012c2f383a3017e12d406a815b1b960cca0adc47d0746056c6018e8b01ca0b1c132816082b712d406a857f02b60a1c145c2d302c1056e378869b0a8a0dda05fc04b0bce056c1d1828b001e02fc13281610b0a0dbc1b9847f1d160a6a1b9c6f106e611de0be846985a603521b9c3730a9a0cf451e436f8de20a143478d9310fe05ec2a942658de22f642dc82870d56010c332826503f102fe1d186f10afe02fc14386ab06ae19941338bd2817f15fc1d183a10de202fc349866504ce0dba05fc28500be02fc14d428b87421bc42d58c03151205d41458d7d1b250a2e544817500ee1bc42a685530a6e2a5433f82871baa06442d2415b8096179c0ad828a8813172c4ed428b8746372c6d9824b0de204dc1cb848308ce300c0688c690a160dac645844d188e2bfc15f415b874611a40988dcb01ca36cc12580030ed22d94285850d023a0a2c07286f11aea070c14d82c90b720a1c20480d48097179c10482991636056c025832b08df0354199c2c901c9056e58d813b02b612d416780d482b713f43728483054203240ad833284fb16bc32b81d304fa169434a82d90b0511ae007826c887707246ba424d801e276a016c24d005910e61d08582886f2fb412544338b5e1f72215ca6b0239108e41381328843003c20fc1db0dad0fee2d583fa882311cc09543fd80de04aa1fdcb8501a10fde108847487e7320409b43f1941604aa1c2cb2b02750d061a081371902034214cc137026617a40664239826e17ac09940978f061ebc40482990472025a166cf45035e0a6a0acc455198633da0a0c2d1027f0b340b040339b460504019411b86ee04fc07d4033806601dc03c811b07e62c242d385a3070a39dc5b085e11065046e023811b1b1d05060b1815901f600cc0b3807907e205041f9c1eb16250506601804713fe050473043f19612169c2d18385002639dc5b08141828219d2071c8eb01c509e64ae895b08a621120c3c18704f1025e3508096816f16cc05b43ed88aa3e3a061c5af018500062f5800087cb12f436043df897a1422089c4bd07e100e6089803887af147c01c43cd8a3a00e21e4c51b00710f0e2798038875713c401c43a989de00e21cbc4ed00710e0635b803886d300541e2829285cf1044173409d813a04c204ac6f10129056e02d815a86cb016c60c40238956008a1b0cf5f01e50d6659380cc814b02940ab43578b723d5200fc01f0b350d4e2d785e281eb03d409943478c2a1d0a19cc5230ded0cc62fe8156861f29d431842ff9b720472179cc5d026d0bc6465812a85d33a6c06642e5952e03ca16fc83504950b661c08e12858314d409d42bf89ae00e215ec2d7120d003e0078c3a854f003c39142a1801e385214dc00f1c910a4600787188183003c0604273801e1aca045c00f011509be0078c4a84db003c7744261801e201a0d4c00f035109760078f7484b7003c79f4211801e3d6a104c00f1e71078e0078c0c83b7003c79241cf801e285a0d8c00f06c9065e0078e8882df003c5754161801e249a0abc00f10dd04ee0078968826f003c4de4133801e2702098c00f138904ae007897a823b003c4cc40fd801e12ea079c00f13150396007893e81ab003c48640d1801e26da066c00f135d031e00785c6816706ac0e740a58042214c6b68856812f132c268814d012d02860388e3f0a0902764dc89b10aaa0a544224093801e37147b3896880ab003c4cc8955160e2432028c00f133225ec49f883d135d013e17087f68033003c2b78998802f0cac0cb8506801f003c649800f002e330400c88ff1cba005c00c86c3001e39942da82bd1d663b2a013ca6b007500762ec847b0bad003e00b8019001e013c352801d12b60d0401380511f1233bc2568b2b0db21b6c35d835880a3005c00c8131007204dc00b80190d86344c5b58eca804f007400b8019199500762598db5003a014425980170d8633bc5b5802680a3003c76380510d7603ca01dc6bb00710076007804f007600740f1405194d600e201dc00f009e0b3406a801d82ae2122007c03b00a2005c00e80190dde003c63d8116801f1afc02880170076003c35e803900aa264c490845b01262cec014843b1351024e028800f00aa319c00b803b003a024c3a086bd0b6e097202ac0390076003c02a845b1a810156028803b051e003c35e805516761c744f88ed9170a324202ac03900a2005c01d801d01261d0402a828f053e003c35e85b7014a04ac37e8a4b0a1a15744ca409380aa005c00c8e6280ab00ec00b801900a20074147800f0d7a326c35f8117178238cc6db89851496246201dc03b002e006402a892d12b602740b78092813b005c00c803b00aa256c25986c300a217045b58c0a812700ec6bb805599820152046c50d044d015600b80191926045c731403b8d7e00e400786bd00a20d741a18a6b1d8100b611e8208802300b416c400f80a21af4008808d1c4a00ec35e8051001e3c6c046835700761af4028800f1e3602343218e38801f023404e86bd0022003c06680550052014459d80a1157e024c4b240a1811a0144620408d811a027635e800f019a015400c805117aa3aea046cd4d001f003c3618016801f0044028805500323b2c008800e8077004401d84a91a26003a01dc01100a209b400b84ad0d86344c76540118022)) (q (ReplayFast.packedGroup 6 0x357401d407b8d4e205c40e8a5716fa1b24012807b0cd90b4e172805b05960a8414d807912823d140be82c71cb6210c0ef835d0b9218e474c805700be0fd43538b6f102e20742738a5716fa2f1c781807b9ad608ac2ba40578c720a6c15082810486015a03cc62500f1016e163829b054204cc072828f059203540be805b14be327415386db00f619740688d5b05a6017c75e844b081a152c21f808b075e2e5a03dc2c7193a1b6c15080e5059203540be829b00f60b4e02e8281058a1b5a03dc29b193a0a9c52f82c70542039416480d502fa04cc03d805f1d7a112c206841705a6356c2a584af03d716bc099811d16f60afc7078bd101ee161c0f5883285a712d4240405b8542039416480d5058e0a6c02d805905a609ac03c862f02620bde09985e70d7a00ec2f0824b06920c2436c8cd114d6142c068827d023901e603d80791a3a043a169c0e50592035415082d30dd20b661978bd685a7016c02c82c7026618bc150805b01ca0b2406a817d058a0a6c169802702390b4e29082d30cb209f2169ca2901a10b1e14d82a1050e16e416380e50592025406a42c785360a8414380951e890b1619e834906da36cc12542998baa1c9a13ec5af095e19846f781d10e25027e04f83ac84cb12bc41d420d8f8a03bc7b441e58de228ec197832114ea14042278e3d1aca16fc0f2420980ee01ec4fb41fd895e127a0e4c5fb19c906de37485030aa5063603881f3105208341d6415b89b2339c1d5411985b22db2086c50d1e4502fe68f811c80df01bc08e409787520f0c02f4083889a0f342a7404b81ca1bc414d82c90b720a1c06a8431038a06ba01cc039044e00e402580638d7204c2025c137009600e417680f308aa00a411c85f909ba056c0b0806302ae1c5c39c8083017e179c04b8a89028e046451687830f5e063406a81b7023a143426684cb021a174467d41b786722a220c6c0f302ae104208cc063017e04dc0ab85f90472012c01c82ed01e6115401484dd02b6058438b87390106179c0c680971512051c3d9812b0232047419c84688233115428686dd076a0d3c1714097826e0bb422a84dd02c2055c06881c7012e1f7c432408382ae16ac1fd80d1012e1f7a031c0bf031a08e4378815b02c2012c07981370bf200a436184550072055c2f3811f010603442ae806300be113c0db81c907f6292c09587df051e0a5c08c8a2d01ca0474239831b01aa10743e284d48393113c09b80d10aba1bc40b0845502ae1a6c348827f1972002c21e812b0232292c5c2811d052e1f7c26a8a2d08e603520dbc47702c1018e08f805d050a0f7c23b86f10836204c3328063001619ec217854e8107047c11c80bf0de200a401c85e70b562a240ba81b70106017a0dbc0bf047200a42f3815b0b562a240ba80770de2300c5b68191073e1fc454a8b08831b08e43788029026e055c2f38635001e16ac54486930d22051c142844f0a82017c08f8716817f02fc0adc2390052012c01c85e70b72056c08e818d001e052413e8ac501ca002c16281b7027506360ad811d047200a42dc804b0072179c0c6827d158a002c20f81b78b721bc41438175151e204a0c6c239005216e401c85e7083e1bc41438a8f0cca36cc20e826502f606da0adc2390052012c07980390a1a056c0c680e51792076c36e418d8a1a137438580d50dba0cf40d781da82b7012c07984dd0052115409b85e7001e172c2e68149099603946b887be807304dc19f81310bee17e4060824b009603cc0ab8349007213741638299061a276c5b28a730e2e191c28982e280730cfc098820905a6056c060824b026e179c01c846b0b562a24204814702ae1a8c3bb82f706920bf417a812503fa1c5a01cc33f0412056c169824b009603cc2f38453023a0f2401c818d0499063e6e5844f09a9063637885ab16da2a240ba87f106ae0da41d24039809603cc229811d07921a7419f81310412056c16986f10182092c09b81570bce047c0bd83c30e2e153424984af031a16ac5b68a891d1e00e415f418d826e081c1a480d1001e07240c782bf0206281417e84a50ee60ebc0c6418f87b63a3c2ef85890fda06640c7433f8182092c02580f3026e0cfc066826f07020d2422a86a30eee17d42f9815705ee0bf417a8125021207f40d0433f8bce056c169826d0c6a003c2d58d7885ef173c4ed42d3849604cc5f68136858f115460887270aca174c2e8856b13e90a663b982c682b70a84125813b067e030402580f3026e055c2f3815b0412033413782990dca0e042f985f508aa1c9c39287730fa21e9416383010da21364169819907e10b4e22a82b301460fda163c2f705ea042408385cf040a068436e851105c5056e12585e702b60b1c601834102750b1e125813b067e05fe211813682b706e405f414f8792127a05fc1410275012e0ad85e7009602fc0a7813b155605020adc0bf0541053e05f81370266076c41340bf809604ac09b85e7017e08e409884fd0dd21cdc368838106560cbc1d185830902121c25384b5023a234c037817f0b5e034205fc04b029e02fc02d805d075902fe0a785e7009602fc0ad8589047e119c109415b8de2056c06a812117b20a6a0adc15b0909053e2f3804b017e2db40958137094e12d408e80d505a6053c16342d381a20ee416987d702c21ecc0788db101c90cce2ae83b907050b1e22d8397090e) (ReplayFast.packedGroup 6 0x6c40be84af020603bc163810f071204d4029863708320e5c4618281058a071436c824b099239aa09ac0ef095e05f443b854b0912002c285827b03a61b6411d833d03aa02f2087c69d0ae22bb44f584d9105a21dc56d86c90016092c180827b038a0db2081c2e508aa00ea055c041006601dc07282e905360a84099817d095e02642e4809b026206c405580f301de040c01a86328207179c10f805d0502090c1b682c5038a092c56d8e6b14821b644158d6b14e605341df823d0415026e30c809a815704ac099813103621f5426c84dd079212742a583c7058d010603b811d026635ac5378bb5054201dc1ae829b03be00cc17480e5023a0104147813302ae03ac2f382e3074e1cb43ad80ab0206043c229845d08be0f4c0ce85730fb629dc3b287fb0ce6061c115804d0c460aa2087c71d13d62df42b986730346061a081c6b504dd02ae1508077006604ac072828f0266055c17485e7053611140be86e900f2026c25a808b05ca096c3bd826f08f22774057811f04c6068c0fa404182560a3c09981570bce04c4314804101f6040c3b38ab7176a29bc6b582e3066a0e9c3ad874f01560a940ce81a30d9207340c3882b177a043c393845d08be09ca087c69d08f2036416186d3092102ae0998a6f05c61d6c1d381310256055c2f380ab093215e418a831714ee061c0fa87fb088a19ca055c2e30f8604c409585e70712096c1088393071a02ac02684e9021d02ae171815703420c5c364882b168e1d8c2b982a90ab6055c171827301560682087c5e702621b1c4158763043e0c5431b82a9014609d2081c7d1104a0e6436386c9054a15e460d83930e5103ee43680e38d7a092a04cc17d013218a205cca7714ae052a04cc6e900f218b420981b680ef01dc17882cb0536396c150817d0dd201e404d8099016b1ad4615409b8a061ba40db83650826017a04cc29b0596210c01982e90bce077c150835d096a12bc35382e51266205c40e839508a629dc5be8d6d0af221d4335866d04520ffc124857480ef0b2c421829b0066396c17485e703be0a841ae894100ee026425a8b9105ca139c03d409985420a6c01982cb02fa01dc04c86d50dae276c285833d1256152c20986331b66230a04cc0530c6e1b5c19e88c280ef0bc43538e5b05360b2c3208941108600cc17485e703be0a841ae8817103a29dc52b8b7d0d8e1b2409680570ce6179c1658e5b128200cc40b8a570d921b1c31f82a10c52012462f805b8d7a24aa024c3ff088204b426c817d1282210c1ae82db06321f1c1a48b65011213a428580490a95015e1158575030e2c441c9875d0ab63d4c2bc403380ee3d140198c9d0c2a3bb403b82cb006618444a085e7065e0b92024c94110861a9c36c8817095e295c4998517033500ce024829b00ee0b2c7a2805b054230ac19b80b500ae0b342dc803301c5015e150829b00b601dc7a282cb009230ac05a82e5054e015c16682a080af186c14381c5197624ac5ee833d1282179c18086c910562094257876f12660bd422982988093012417280771e8a02d414d80770596015c153804905ca3d1402d82a11cb605f425a80990c4e189422881b6813312d40be89411d32000449c85af075a0a041218f431d9e0db40e883a111d6058c05e80fa80af012417280771e8a016464e404980ee0b2c421829b0bce077c150835d0092182c64e86111cb6047c03d894080931b5c03b82cb05423d1419e83491256012402b89331a3e089a024c62b02ee0c7c024405780ee0a9c7a285e70542396c353881d02fa12bc5be80570cd61b54220850b036e3af42a5407780b6159c14d82a101ca0a3c16480d500ee0a1c30d862b0c3a182c0988177058a0a9c08f80d502ae179c0ef81af038a092c18488c71cd6290436c882b029a080c10382050dae29cc3b182e3074e175439687470e4e069c24b8099017101de09980e50592035402d829b054205f403b800b04f6026c1b6833d0269026e02d807700160a6c099809b04960d2409a409b821e179c09883010d9220bc412882b00a60a8407282c901aa05f402d80770016091c099828f063e36cc64e8413081a0a9c4138acf05720d44285854b096a12bc04582e5023a109c3938c1116f6159415f8273020602bc04d41358dae18d431d8f3701a101de07282c901aa0a840be810f026204cc147805b0bce0a6c0ef814702fe0b4c18086c910561dac03b8613193a36cc09a824b0692290436c8c6d17c629cc285833502d21d3c0698189058501de08782d30486014c03b80e505920354150817d02660a3c14d82a70c5e209c5678413081a105c15c850b0a9604ac25a84af0116047419981eb01a10b4e150829b00b6039416480d50266043c098817f02fa230c1698c9d00be0a9c75e841317da2b3c125850b044e152c5bd84af02390b4e15080e5059203540be829b00b604cc087813102fe0db413582f71d3105fe0a3828f0bce0cf40e2816704960c244638e6b14821b6441588270dae29cc6368be30ec604dc31a82dd074e034464e873d0eaa09f408f8c9f023a0aa42868c06821f1844087833d02fd043e1508625021e0a6a163c41308a101e6140824319b9016e163829b0542016c7a28e5b02fa01e425a8059193a0a9c1d6828104862cb41b6405980b23bb203cc2a10536016c16580791282179c17282d3054e0cbe353881714ae)))) (q (q (q (ReplayFast.packedGroup 6 0x181c0fa406b81ca092c00187df0e0a1da40ab819711660424100804d0bca192c089833506f21ccc0c980dd1ae9018e231810b153d00be25781af028a0a1c32986510f5a148c1aa80a709461354704846703ba19ec0fb4013895e06bc378817d00c20a1c2dc86ab005e373c04a86530f5a1f1405384a30236004c1e5402f8b7200ba02cc049006601dc14d82a100b201862d98287035e360c04a880d0f5a148c0fe4059804e003c136802700c6009c00780d100920a8401c82a701ca00cc02c804b019901662ae80b90fbe0162024c027006601dc14d82a1009201ac0be86e900da140451d838100f20b9435a82a7007201842d78b75073e1fc41f48e0280f312d4701848080d7009c09980d10c7609b435c804880c3009c09580e5051e281c174404d979e164c2c881cb0bdd01260138131026603941478157006601dc14d80490c6a1b6c31d86410c7e034402682e90bf6018424586bd04960d2456d8e6b0db202644154061823a03ec01d404d8b5e01342f286bd06a610cc69a8218809b160c747804d0866364a026c4b5090610cc1a64049809a136403b82a102fa009c098812b02660394147815700920c545948603177a20ac5dd82290ec62aec220805b05521b5436b89db0a160ae4125854b096a022c25782e50e4e04740578cb70d7a0f4c2b282a68093136403b82a102fa009c09880e502ae0a6c6b586d50dae276c285824b00d60124220805b0a9607d425a84e705c90126035815701d6077c1ae804900c101ae270822680930c5c0248bba80c315d425081f50ce21c3c3fe801b0f21016e6b586d50a321b5a026c027026204ac09980e5051e055c03b829b03be0a841ae805b0886111403082e90bf61b1c36b882b105a0d3c1a88b470ec62df403482e30cda1d7c13b804d043e0c54114866f05520e2412d80a3096a084a030c6d5004e02140358027026204cc03b829b054e00e45b186d7105620b415b8b4316fa097433685af00c209ac03c4085804e276c03dc2270495016e013813100b604ca03cc1ad03a207da035c9db01c50186285850d023a12bc132871280b7276c12584f700931af401c40418c820182017c439174a02f404240278596009c495805b00820c0414d8077054205f40a2804905ca12d4035836d04f600bc10682fe805f0b2c013892b0d4e205455b802f044d01ae19e81c501de24cc04686d880930b2c013892b01362504353881714ae012435e8d8880933574113402780d6396c01382e500820b2c04d8941061a0c2c14d884300ee077c150835d00f2139436286a700f62074320863f16fa15d4024867280f301ac72d802705ca0104165809b12820c34185829b0692016c42180770d4e1b6440b88151722142c52b82e9004a1b5c6b581f50c6a014c13e82fe804f01ac14d82cb0692016c0208301006601dc15086d716ca18d4615850b00f2009c4994079896a03bc13e849d093e01e41e280e10d1609ec7108dbb1b26179462c8be681370104180829b006601dc150806d8dd2337436882810a05016e02d806d054d016e165806b1cb624e45f1805a80db0b2c0358c2d12721a9c40e89f100b3016471b406b853601041808077028a0a8202cc2b70dad010614d82cb054200cc02c86350082360c72d8c2b0d6a250403681c905d1010602080770542026c0be84b5059a1bc4035833d0db229ac28583970a9901ae020807705fe12ac02c829b0596026c2d9833705420a1c0368635006605f47228bdd06be050c02f82370bca31640358be70a5a127204dc06d05d201641658e5b18561ad40e48940813305341d386630216132423c872680f31f147b4406d80b20a6c165806d0b7216bc616406d80820164165829b006601dc21c8ba5017a01e40368c2c80f300cc14d80590c6a360c150406d8866374a02cc04100ee12d4150817d0d4e20745be829b0596276c49586b912821b5436b80590a160cf42a582cd0882396c3388c9704d60ba41b681e71b6501666c982811b26276c36b892b067a0c741b64041859601644a0804100ee0a840be86e9016a1b5c4ed833d12560c841b8405985ca34dc26e82cb0d860104353881714ae00ec12a405388922ed41d34041853601dc150828717ba0b94165884300ee0a8416686f102fa0cf40f2894115e61b2467b86cb09b210142738083038a32ec49586a70db2205c3b88bb905ea311436b8a73029a093c37a403380ee0a6c15085e700820a1c04c8033059625043e78bdc807b15c42bc855b045a007a019c09b05420a6c03b8041013204c4072828f00660a1c17486f102fa06bc5ee807900a6016417280ab011600f438f833b04de071421a84dd010500f603b82a1053600cc174804101ca0a3c04d8287013206bc5ee86f100f2016417280ab095e0474029817d026204ac18f88bb0496000c3c787b301d2153c220868300da0f3c01e80d11aaa0f42074c50b0a623c8c34c85b301a102ae1438bdd00a61bc403c81af02fa179c65186870aa6017c6d98167089a1a0c08d835b11d607dc6d380e904120f2406884550aaa1dea02cc17d096a0d7c02c805e81370a6c03b803300820a84143838904b61bc40be8bdd096a01e41af8053116e017a04cc28714ea1b9c16c40779e8a11ba020c04100660a6c150807702fa12bc04d809880ef02ac020803300ee04cc07282e90bce0a6c15081310c52) (ReplayFast.packedGroup 6 0x2e720c4c01710e504c600b8130830f005c4b5417f802e243a0bdc017131905de00b89c282df005c4dc4169802e266a0afc0171361056e00b892882a7005c4ab414b8c0e1b241168572828f144c1a886d88283295c1bd8555091e18f4076c3491a1902d625380b4815f1a8414e80db09b60b841d38be10f3a0f4c1f3837e814b005c4be405b80b619c2027cab708b6143468f842701b608cc027406d8b66029202ccab708b601b402c8a6a811f023c2a08345042902962f380290c9e360a036c04d0a82347a033c12d0ae6100411683d4809b2adc22d8a6b1a3e036c1da8253009d012e51588651902094426d403f89ba029400ec6a7000a205a00bc0af00ce1ba4001801d00da007400b80d5015e007400b828a803b019c001832b003a186c59c8503050a06ec5ee803e803b019c0578003065605040b0801d18e211a200ec14100961ad436d8381026e09bc01c80cd02ae1ae4079824b08aa030402687250e4e1dec08985130a221e943f6838f040e081400e827309be02b4238404b80060e0435a8141026e09bc01c80cd0d7203b407980c108aa012a0a1c90505d6247a076c067065602bc27e8b1b065a29d431080cb01da06fc159414180ce000c00b8561015e220a067c10b021209ca057c0af019d047e06680f304b63b32067c017019e047435a86db0702143435c804c819f033c057c00300ce1b9c1958a451a4229d405786d081cb050406840cf80ce000c19580e50852033a072c4a7023d033e00180cf002e1ad406680d107021b6c09b80390d72092c079815701ca04aa067c0670656033c0578b3882832f8c125413582ee0314080412797c60af2091c94d128e2bec4a2411f89fa019c59c803500e901b60be8268802f01b435a80170d7234940018067065610a200bc017017b0a7c001401780da1ad41c086b9002e049c08f80bd08aa046a08fc93b17da24aa05ec06d0d6a0e0435c8017017a1a9c40b881d145a2df408d8eef142a1444289811f02460b5463b412392a22514489863904e235ac09c86f4823f019c08f88750246297c1c48cc6824f24f405e80f985aa249205ec44700cd01b635a801700da2cec75180bd0d4e205c40e8a7713e22ab40938983135226ac6408b67144a278c0a9842501f1049e001801700da02f4353881716760e0435c811b08aa049a05ec06d167626b400180171312019c195838108aa2a4c4bc406d80061ae472980170d720e0405e86a7102e046c22a80670656049c2ab82d505ae248c48480cf00d9049e5168a7700ce0cac3dc89ed055a13640cc8bef1671046e1cd8986817b26b44dd80030aae005c4c4806706560e0422a86b912a60a5416a8725124a1e9406782af017a2ce206cc0d91a09005e00184fd002e129c0338df3167200d403a8882802f019c37480170006019c35a811b16760e0427e832b167231c42f38617055a066459a89ab117e329456740178006005c033411b8006019c374832b097e31c444141139cf21762087c2d51231041e3278d86820702ec15840fb8aae17d40cf857281f3115c07c40e994ca215a072c4550aba281c1ca87f50ae20a7426f828d0fa1012653b8048817b028c0ad40858baa0bd2033c6b5010a02f406e80670d7203041c0813701e6033401c8a070255037616882c0817b000c0eb80628173261c2ab8982815f02bc15640b587921272057c1b50a0502ae1c786fe814f354c55f409b81a218ec20f40999a4621d417184c10482068204ac3d7001502361ca8d2307b221d422284ea811711e402040858d6a0212027c04f0c99021617986b9195203d203cc96113562d544d6406780ce000a03bc07900ee257203cc50d1dcd01de4ca8b55132d01ae0b8805e80cf1df4049406382823c8409d4061801e2924068405982a620e2028c0f30fea04aa025c7250fa20126032812a807f162469382b2806705ec1b38e82804f0ea404b8dcb050a183c0938376802713742c740038096004c013811d009200cc03b829b054205f40a281af06020794098800309b2025c1cb823f05ca00fc59b87a910561b3401d8038807f0e242c5825a8007009c1508049053601dc0a2817d009606bc0f2813101ca01446d9824b00061f7c3d9878f006604ac3788013023a199c07581df00b2160435580d105d20ee4543855504360aec382803f0a2e125202cc0270542012414d8077028a05f402581af03ca01446d98e3d067a1bc4019863504ce1b74005850b02be1534645854f057e022c33d83db1d1e01640b785830199016631a80270542012414d8077028a05f402581af03ca04c407280511b66092c00187df0256004c08e828f0e4e1fb402c80d10c9e0a9c01c85d680b30ee41c182bb0b31014637883a91c12020c0e2404d967e092a025c027009a092c150829b00ee0124143804b01a216cc0d780950389012e013804d04960a8401980490096009c009811d0a1a0142026c027002600be436811c80270a6c1508049050e009c019807700b21ad4098806101a205140d7830100260ba40178e45089e11346d9803b02561554072824b00061f7c3828769067a122c147815701d6018c03587730eea1ddc5a387270e8a20c4588845501e601e4033864b009901e6230848b01d601e404281470a26002c12f85e507b6316426784d917cd02160c983351aea1ccc06e40798212041c26283a70d9a)) (q (ReplayFast.packedGroup 6 0x25e47858e35132e192406d81c08157001c4a78953129202ac4a24001815e02cc0038ea31d563c2c75f80011e5102ce00184af037205f406586130b12103c20a839f0a96040c3e282170165032e0018dcb085102be01381df000e075c0d381cb039a03f4026c6a7102e29dc5568a5718c2013405e86a7102e295c53b89b5135200941ca85fb007a3392026c0bd0d4e013440a89db16ca0d2440b8a5718c21d9c53b88790fc2198c2aa8b7902a210ec1174027800e05b401380af1d46032c4ed81a88197000c0dc82b10196129c1d6805d00e9012e0b7815f0aaa012a07ec6a7103a27c440b8a57145a2054570809594ee2ab452b844903ee066c4da823b1359013626e84550112348c4d6402785ae0752003c003000e01347908539009a001c04a8f21012602740b682d7004e1a9c40b803b01ed025679080930b6612bc42a850b01bd01360018007009a03f4441812102fa02542d582151c8203fc32a880d029e113c30e830716da073c1cf816501763cf20a7c00302fa057402f87ad018a3cf207fc5ab0de203fc227861d0d2103fe00185ab042a37ea04ac003009a03f4441812102fa1bc4022805901d6009c04a40fd8006013400385b3050e1bc4040804301521a6434d880d006601cc20c817501fa328a040c0030de20a1c2d98121035e05146e5844f0ff231d44068167039d0136001804d11060114378817d095e03fa02cc2d502b5013600180070b6608cc143818f0de2010c054814f03fe1a6434d87c50c9e20340cb830f1431009e003858d0cce08ac3538817102a28b452b80e903d600144bf896d1306013402c837b03c9001e0138f211d8e001c040820b05a2250c4b189610aaa0a5413c40818006024c2a38f20800f000c0498f21095e001c2dc81b9169a157c04082b513fe06b40bc82190db1001e1688f21012602740b681df1096001c4b1416d8a8e000a04ec2d1030d001e4ac80bd0d4e20744f888170ee2295c5168a77128625844ad8555141608741bd8c6102da08bc1a4800703061b640a682f88097012c4224027804e02740b5c2d702fd0506329871f0d2d0276001802702a60b540ad80f10242063c08a809c804f000c3338209004e050444180eb02421a9c40b8815145a2adc074801d130a25fc287896c8283000c01382090de2220c0be8045012b020c5ee834b06e9020e001812104fe0a1404a8097010634cc0e74095879a0252013c003041203c4013816b057a0d8c0f386a7102e207453b8a5713e22ab40a0416b8006009c104866701d604840d7833d0db200fc286897e8067000c6e581811c4e38f413385c2804f000c078823f004e0a1c10486f100861a9c0548817103a29dc52b89f10d920c04713816b02ea38f41ad88eb04ce36940198199167615cc716402780060a1c37880430152009c1eb813c847f000c1048121035e051419e8dcb0752113c52381ce8413000c3788209110612bc0be804501ff03fc070807d04fe0ddc1ba8dcb067a0b9c65142098cce08fc0c78035179a115426e8ac100420b5c10440358006063c14386f1094e07cc03580351b4a38f4475817506be01d20c7c003095e05f40d78145031e059c1ad8dcb089e150c651423f800603c41e4818f016a010c0138003008602a407882870de21a9c40b8a570d8e1b2426c83010a9e05ac0ba833d1c7a0d6c36b88eb04ce36940198199167636dc7118ad7169502d637884a7072e02d456e8a990901063e001818f028908f616b88f884770dec0b6421384261b1a0f6c1ed0372011a10dc17d079212bc10d854b080e0afa11bc539000508d600184b5062508ce00185ab1b45041e2d5821505f608d4083421f83be058e4ed80bd0052305c6a98f17043a087a091c075000503de0148a7714ae1b245d680f7060a25644b0806512b503de4a685570245020e00186f117ba05f413f828501060dc4005816307ae03dc0e780c51b0108ae4a28947178625320e9ca2703dd03be00184a703e601ac0778df30902010c21688770016074c6f3404d92da01344bf4229995a02f436386c9025a254c4a28947129a009410fc3950079086e257817d14fe080210cc50b0d0d08562af80028427072426e8f4a84231bc40ba83d704c10836435801d1311082e6fc80028413007447f40238046000a100c17d095e03fa074c0e910a506d61568002831b000c25381f3075a017419381bb0de218ac1428ba7048a1714745818d07f21f144ff847f15ba170c65a40af891a000a055c63b14b228a2025c4d30aaa27c41de829d01b61b3c43c804b015602ba013c0030de200a414380a9004e286409e4129817a33dc0948cf48357000c1e486f102fa12bc013854c827b179c01486530d2d01ae00181b50356364c035403580060a1c09084a7030205ac536844f09f600d409e817515ba39145428da483fb265c0aa890a83ef145c5f8405b83ea15d402d41cd833a07340b74141828207ae1868d0e823316ac08c869483cf253c4a483bb1289053e0e98ea8806f12bc1f78037029d079638b8d5f034107762a087ff05c5005e00b83e483af005c63e409d802e02720eac0171615073600b8e2e8047005c01141cb802e0a8a0e4c0171f09071600b83ec837f005c7c64115802e04520dbc01706c106c600b8c26835b005c6ce41a7802e3b2a0d1c0170361067e00b8b1c833b005c7574197802e) (ReplayFast.packedGroup 6 0x1c00080dd00b6032c091807f00e20e741e28387081600f2006c021004a00a400686a719ca205c53b8a5703de1c6c096801d09c2072426e8311130e023c0d0400d8042001405880250052008433380070b1a001400e8043001a1a9c40b881519ca29dc52b8ab703de1c6c27184e100360c440d0808f009e2652006c5b3094e20ec06180a100d607445c08ae9001a07e43e28d930cfa19fc2a4402180020bb41ae809d0d4e205c53b8a57004a00a438d8ce503de04b407580f1004213844c18987018e2462078c005013a0094075802919ca1a9c40b8a570e3604b453b81ef06ba0004176805309ca02ac1168dc3028503ae00080e786ba045c0108226813b001c04e804a818f03ec055409d8002016c03986f1016d012e002888280431a9c40b8a5709ba1b1c22a84dd00020bb43538d371582205c11880210806012a00fc4e309c215cc0a5801f030a060c392845b098617744ca400781ba001c0028001018e06640128b3b166a0d8a01ec4a701bd006e00288fb02aa2572003c02500510016002801b0139001600e80070036001400086bd00ed001e00d8f21000e00f43e780e6800f006c7908001000a00f4113800701d6039c180820d0bd61af46b48986807b03c457a801d007a006c16881c881e3007401e8005003603ac10685fb164d00f60b6803c800704d400140ef9e82000a050c0a1000503a6552800281cf10a400140df82e2000a054c0a90005036e0908002817b02f437d40cb8e5e000a064c0f10005021e0438002818f2a8c001407180e2000a05dc0bb0005031624d8002818707cc00140b995be000a039c073000502ce0a48002803f02f400f40af8506000a055c0bd063102961778002813f372c00140999792000a04ac329000502360628002811302f40d2407f855e000a03ac3230005019e192800280b70c6c00140598376000a02bc1b3000500fe0dc8002800b0014105803d80363c82003c003095e0324679809f07460c0a002c01b1e42006c04e801d0006151c33380eb000a00f426e8006807b000c2d985470036256c1a18a9b14d6142c01f897e800b1a9c40b8a77003603ac556800505a2256a003c455000d004605e84e519ca04b401e82591b860e3c2368223045a0044422405383de260c05c8066807f12bc06f401b800600fc000801b063610a402c403f8006000418d801b055e028c2148f0d003a1a9c40b8a2d19ea043a012c6bd0001006e01f80590006006c01f80011e1a0d74075801d041a0094087404d83a621aa01fc00300023c3408b803f014a06fc00d817702be06240ef831b06ba1a9c40b881d102a29dc5168b7d0f26089c22a8139038a21d405182b5033206c460d8d090b1a17fc03f8d6b03ea016c3c480530c7e19a41e08d84809728b452b8128807f000c00d80011e1a045c1ae80eb003a0834012c4dd08aa000417686a717222b0440b885f12e60e445168a570252180c6ae401d844e000200dc01b00b2000c000801b0cce3c3418d80eb008a05f43788bdd083a0dc4087835500fa00fc041401b8006000418d8144800f2b04010801c8003000479080010126000c00d85390d4e000404e800701ea0d642fd816d102e295c07b82130075006e0008ec7000e0b44768400b92320bac47f40018002220c005801b0002001c16f805901f2043c3538817102a012c5168a5718be31840128c6d009a03a40fa82d500a6246a026c003008a12bc10d813507520102025c0f900b22b1c04440418006372c0f0402b800605f41a38e41095e04d40438c9d1571002e0008883000e000400d835d01d60b7c02c800b05aa015a005c003000e0004063804505be00ac0be84af04ca0804080808701c2002c1e38b330b41002e001800b13ee095c43482ab06d900ae00d8001000e075c0d3802b00b2072c16a804c8057069c19886a7102a2adc40e89f1102e29dc229804b14ae318404a401b8002220c0008045000605f40734001800e077c0008075003608dc05e8617179a05ac1b186a70bf62e4440b8ce509ce139453b803d05ae00aa00dc0750002077c1ae800701d608dc04c80af0d4e054c0ce815f02f605dc052811502d2207440a86d908921e4c286851713b635ac02083350f761c4400d808c8133001c0008075046e02ac0c48153033a057c0bd81bf02ee029414a86a70db2205c53b8771033e35ac539803b08aa03b409c8098815f001c353881714ee295c1148057817a1a9c40b8a2d01d2205440e87930ee2295c53b80af18be31b40448057004a31840fa834916ca014c331896f132205341ca85fb007a2ee202bc0bd0d4e0224636881714ae317c53b81b712da260c2fd8ce5061a015c354852e815f25e44d68989072a08741bd8c6102e502ae0018075000212bc05585af03d902ae003807503be1a9c40b8a77145a295c11480ab03a6022401d811b1cce31840b140ab80ea001c353881714ee077c52b8229145a03ac4358989000a318401d821f1ccd01d60018001000e1194061816d02d60d8c11e86170bf61a9c40b8b9119ca29dc186830b1a6202241ea83f500e9009e00180ef1b260c9c70f4001800e009c000823d024e185a013c00703990006075802703be000400386a7102e28b40748815156e20744f88a57015602bc4da8993130a165c6368bb514de0b8a057c0070d4e20744f88815156e02ac3c9887917c6))) (q (q (ReplayFast.packedGroup 6 0x42f385fb01660332007c0010016003c04d40118002001400580cd01e6096c26e8aec801f0024000800b000a03440d1863b0022005c09b80190132003c0b040198002007a008c00100120014005800701a204ac31d803b047204dc00c81610daa2e143ef8b4314ae1ff47558d6b18a617b43358b63178e1464008872880330024000800b007604dc0d18099086d005e35e800101ca002a007cb850daa2d0c0fd400b8012000409940098002006c09d8017023a2e0c1138001000a002401c81370036076c00580f3002e0474229813b049603041828b87165620ac41287270ede0212004c009001e006200bc001000a006c00480190b56002c07981db003a1b5c31a8d871cc2011c01f8191032a095c17d8039002e224c08c80a30c56019c03f401d8036002400c85ab006e024a00dc0010016002400c823302c216ac05c84690de2002400c82330b5608540be80ff0caa20340a7861d060e113c5b6854f073e059405d8f3c80330014000800b01e6006c26e801d000a000400c813b001603cc00d84dd0072096c61c87a91056298c0714019800a0004019811d0042002c079801b09ba1154066850d0256096c61c82890f4a1ea41d88ab70f0220ac00c8c0f01b2133436680d501a60c04092817d00522f7479e8161050a028c046826300be0fd429d4033800a0004066800b01e6006c26e825b18721eac4f5802102561ea441586cd060200a40b08065026e11a401480450de22f740be82010d7a09fc1b880e106b500a637880090b660a1c0a28a45008605d4054880d0d3100860008007000a002c1ae825b01e6006c26e8455004204742868c390f5202f2010c001000a0024036816108d200140008039001201b432785e70d7a092c022801b001603cc100802901c2070c03e87e30b523dac75c8dbb089e196a00ec25b0d8e1de4415401b8002007409d80cd0016096c01d803904de006c03d401d8002007401080d500860a2c378800b001216cc14380a9015e1a6404b8211101900860028001003a0474378800b00120204022808317ba016c04a809f0182113c1d481cf07ae04f40a0826f023d0076000801d01aa0a2c004801d00860f2437885b3050e02a4057869b0d32025c40681750ce900761e486f102fa12bc26a854d089e025c04f828517b9003e35e81068017003c0058092801f0004007800b01aa1bc402d828b001201cc05b400f8002003c0b0800b08d1003e000800b01aa003c167813a801f00242d9828700e61bc46c1869b089e00ca005c16d01b6018a004c0010012008421040098002001400e80210072003c06881370aba00240648161001603cc26e845514962e1414b87df145a295c3d886cd0bb2175c11283dd07c2044467a400b80020074010800f017e0024005800d00ea01640da40218d7a002e00080090496008409d800b01d204fa010c001003a00d408e850d001203240b0802101e6115412580d1007a0414095403d800a000428684dd08aa1924325812b021a0ee43d987b705121e0c4f8838b1932062c0674035800200240648161003a0084079824b01a2011400081c708d200a600286f102fa080406980e11aea01f43b4827f14ae18241bb40218002092c01a8385000200740688021005204741fe8136806b0004007802980120004074802582c208d42344021831a002200fcbeb049500761138001049600ec1264011800a001c27284e703e9002600080110012076c00080d10d7a0fca00dc0051e0e2e1a008c0110012018a008c001000a004407980090276092c005830501a203342aa80c102b200ea008c00902da024a005c0010681002600280010012002c079845509ba034406680110d7a00e400d400b8002033400480110016058406d84688017001400080d10d7a04dc01c800b01e6137422a801b80020142005c0010016129c037812a80230004004801101a2001400080f308aa137406680c1000203cc644812a802300040048011023a143422d80db01a203342aa80548023000406d80d5006a0a2a004c2270002004407980d1019a1554060800902c2071c00e811d08a61ee43ef801b0b29007600080d1019a03cc00e813700722e1402487de803b00040d584688013000412583490182004407980d1019a15540ef803b026e00e40078009023a078c22987ed0522044c36e85d70fa2080c10382050a2a187c3a4879901120df42bb400980020014003803b001e00e409b80c1002203cc06880cd0aaa063c1e4812b04b6010c55880a90ef6197c1db83b308b21f4450687e910ca2f3c2eb81c3001202943cd809707c61f2442c401b877204aa008c227000202d406d80d10496030401d813718d20004003813701aa047406b80cd01a2145428b812b00c20ccc3f3845d08be1db40c98d74800f00040ab40058262000600380dd0002001404c8882801b129c06181e88017032c09184fb01bd001e003800502d5001e00280070d4e205c52b800d004a1c6c00e84dd001500360ef80070d4e205c52b800d0036009438d80790022072426e80a68023001c353881714ae1c6c0068e67005229dc026801100a5006e00080e7000f012c00e8025001a001c03b80250052001c0ef801d001a001400082ed06ba048c1fa86a7102e207440a8ce514ee295c3d88b7d156e013438d81fd09c602ac6ac8c1703e2007c0aa8c12800f) (ReplayFast.packedGroup 4 0x884016401d800200540018009000e002c002801704de033400c86db0f4e399c27184e1015635643c5814a80370004005843700290066000807b002f002c5f680158006000409b40118006001400480010471000e35e801700c60004002824b0692005c01d801901e6006c3d48abb003a05f4001811d1a0a33d406981bc8007007400b8045002212bc0018c9d00290076000801708d2058200dc00b000a001c4158a7301da066a00ac00f0076006400d8017008a0044257817d0402000c07086810082007400a805701de06d45738e8f081e0dac2f282170f890076007805d01c21a0400b80871ed60fac0ec401b800a0004007801702c204ac02280f309ba004405c858305260e241d7802b01aa31245178c388033000400880170049004635e8001000e001400580cd0bf6005c0b085c904960064079812b04b600ec22a84dd1aba004441588250d3e15642ad803118da2d1c3d4876f0a22144c5ed8c1b08ea0b8c0348273012202b40d087591dca327c36982fc8033000401d824b005e000400b8161004611a200bc00f046e1af400080050076033400b80f308aa13740058005000203cc3ea812a802f003c0048001049600ec066801701820d2400c813b004e10aa00cc0050016001c5958cdf16820424085808b025d005e0058005001e)) (q (ReplayFast.packedGroup 3 0x540038011000a1b6c00c800d01e6357436a86d7105a1444289834f0692076c5be81dd074e092c00b80990256058462985ed0342003c2b1856507a602b4449400f80060024000800b000a0054008800d0db6006407986d70692092c0ed8017013205846ae882d16fa314c3f786d50a26144400985d9052e00b2006c0030012000436d841f0012000c00580150002003c00b86db003208d400d8b7b0dae2b3c08e833d0a160034253849d093e0f1450280c5041d005e004800300021b6c20f80030002002400280150016005c06680190db60d74095801d105620b45a38b7d0fde358464b8f0313f6051c36b81830886) (ReplayFast.packedGroup 0 0xc00480010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474028 : (runProg 6 (evenMask 217) (s2474028,get4 s2474028 0) p2474028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h27 h28 h44 h52 h58 h59 h61 h63 h64 h91 h100 h112 h122 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474028 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1004,(R u6 Z1923 6),Z2767⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3945,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1200,(R (R Z2164 u105 105) u122 122),Z2896⟩,⟨⟨(R Z579 u92 92),Z4022,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1481,(R u112 Z2369 112),Z3331⟩,⟨⟨(R u1 Z795 1),Z4114,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u65 Z1670 65),Z2586,Z3620⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3866,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1060 6),(R u7 Z1967 7),Z2793⟩,⟨⟨(R u65 Z405 65),Z3965,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1275,(R (R Z2220 u105 105) u123 123),(R u57 Z2928 57)⟩,⟨⟨(R u6 Z635 6),Z4042,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1511,(R u112 Z2413 112),Z3384⟩,⟨⟨Z860,Z4135,Z860,Z860⟩,Z1727,(R (R Z2641 u113 113) u123 123),Z3690⟩⟩,⟨⟨⟨Z162,Z3906,Z162,Z162⟩,(R u70 Z1102 70),Z2011,(R u63 Z2815 63)⟩,⟨⟨Z454,Z3983,Z454,Z454⟩,(R u27 Z1339 27),Z2280,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R u70 Z677 70),Z4061,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u63 Z1538 63),(R u112 Z2476 112),Z3470⟩,⟨⟨Z896,Z4162,Z896,Z896⟩,Z1772,(R Z2696 u100 100),Z3739⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3926,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1152 71),(R u57 Z2081 57),(R Z2856 u127 127)⟩,⟨⟨Z507,Z4003,Z507,Z507⟩,(R u28 Z1390 28),Z2337,(R u112 Z3302 112)⟩,⟨⟨(R u71 Z727 71),Z4095,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1611 u64 64),(R u57 Z2503 57),Z3564⟩,⟨(R u28 Z953 28),Z1869,(R u125 Z2728 125),Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3835,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1025 u5 5),(R u70 Z1938 70),Z2776⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3951,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1212,(R Z2169 u122 122),Z2900⟩,⟨⟨Z596,Z4027,Z596,Z596⟩,Z1488,Z2380,Z3339⟩,⟨⟨(R u1 Z804 1),Z4119,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1693,(R (R Z2592 u113 113) u122 122),Z3642⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3875,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1069 6),(R u7 Z1978 7),Z2800⟩,⟨⟨Z425,Z3969,Z425,Z425⟩,(R Z1294 u58 58),Z2252,Z3095⟩,⟨⟨(R u6 Z650 6),Z4046,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1519,(R Z2434 u127 127),Z3390⟩,⟨⟨Z872,Z4147,Z872,Z872⟩,(R Z1743 u100 100),(R (R Z2646 u113 113) u123 123),Z3710⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3912,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1118 7),(R Z2035 u48 48),(R u63 Z2823 63)⟩,⟨⟨Z463,Z3989,Z463,Z463⟩,(R u28 (R u27 Z1378 27) 28),Z2289,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z688 7),Z4080,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u63 (R u27 Z1547 27) 63),(R u112 Z2482 112),Z3489⟩,⟨(R u27 Z913 27),(R Z1794 u100 100),Z2700,Z3749⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3930,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1158,Z2124,Z2862⟩,⟨⟨(R Z526 u91 91),Z4007,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u28 Z1394 28),(R Z2351 u48 48),(R u112 Z3306 112)⟩,⟨⟨Z735,Z4099,Z735,Z735⟩,Z1628,Z2547,Z3574⟩,⟨Z978,Z1883,Z2754,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3841,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1035,(R u70 Z1946 70),Z2784⟩,⟨⟨(R u1 Z373 1),(R Z3955 u100 100),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1223 57),(R (R Z2193 u44 44) u59 59),Z2906⟩,⟨⟨Z607,Z4032,Z607,Z607⟩,Z1496,(R u63 Z2396 63),Z3353⟩,⟨⟨(R u65 Z821 65),Z4125,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1704,(R (R Z2615 u52 52) u59 59),Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3879,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1077 6),(R u71 Z1994 71),Z2804⟩,⟨⟨Z434,Z3973,Z434,Z434⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),Z2259,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u70 Z661 70),Z4052,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1525,(R u112 Z2466 112),Z3417⟩,⟨⟨Z878,Z4151,Z878,Z878⟩,Z1748,Z2678,Z3716⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3916 u100 100),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1127 7),(R Z2060 u100 100),Z2835⟩,⟨⟨Z472,Z3993,Z472,Z472⟩,(R u28 (R u27 Z1382 27) 28),(R Z2301 u61 61),(R Z3210 u122 122)⟩,⟨⟨(R u7 Z704 7),Z4085,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u63 (R u27 Z1553 27) 63),(R u112 Z2486 112),Z3515⟩,⟨Z928,(R Z1821 u44 44),Z2706,Z3775⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3934,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1176,(R (R Z2140 u44 44) u58 58),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z564,Z4011,Z564,Z564⟩,Z1431,(R u112 Z2358 112),(R u112 Z3310 112)⟩,⟨⟨Z771,(R Z4104 u100 100),Z771,Z771⟩,(R Z1636 u92 92),(R (R Z2562 u52 52) u58 58),Z3591⟩,⟨Z987,(R Z1900 u69 69),Z2758,Z3817⟩⟩⟩,⟨⟨⟨⟨Z35,Z3860,Z35,Z35⟩,(R Z1051 u69 69),(R u70 Z1951 70),Z2788⟩,⟨⟨(R u1 Z386 1),Z3959,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 (R u27 Z1232 27) 57),Z2201,Z2910⟩,⟨⟨Z619,Z4037,Z619,Z619⟩,Z1502,(R Z2404 u48 48),Z3376⟩,⟨⟨Z845,Z4129,Z845,Z845⟩,Z1715,(R Z2620 u59 59),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3900,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1095 70),(R u71 Z2002 71),(R u63 Z2808 63)⟩,⟨⟨Z443,Z3979,Z443,Z443⟩,(R u28 (R u27 Z1328 27) 28),(R u112 Z2268 112),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u70 Z670 70),Z4057,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1531,(R u112 Z2471 112),Z3441⟩,⟨⟨Z886,Z4156,Z886,Z886⟩,Z1754,Z2686,Z3722⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3920,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1144 71),(R u57 Z2074 57),Z2844⟩,⟨⟨(R u27 Z490 27),Z3997,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u28 Z1386 28),Z2329,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z720 71),(R Z4090 u100 100),(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1583 u91 91) u127 127),(R u57 Z2496 57),Z3524⟩,⟨Z947,(R (R Z1825 u44 44) u52 52),(R Z2722 u61 61),Z3782⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3941,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1189,Z2154,Z2890⟩,⟨⟨Z575,Z4018,Z575,Z575⟩,(R Z1452 u61 61),Z2362,Z3319⟩,⟨⟨(R u112 Z778 112),(R Z4109 u100 100),(R u112 Z778 112),(R u112 Z778 112)⟩,Z1640,(R (R Z2567 u52 52) u58 58),Z3602⟩,⟨Z1000,(R u6 Z1914 6),Z2762,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3831,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1013,(R u6 Z1924 6),Z2768⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3946,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1202,(R (R Z2166 u105 105) u122 122),Z2897⟩,⟨⟨Z580,Z4023,Z580,Z580⟩,Z1482,(R u112 Z2371 112),Z3333⟩,⟨⟨(R u1 Z798 1),Z4116,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u65 Z1673 65),(R (R Z2588 u113 113) u122 122),Z3627⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3868,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1063 6),(R u7 Z1974 7),Z2794⟩,⟨⟨Z421,Z3966,Z421,Z421⟩,Z1277,(R Z2221 u123 123),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z638 6),Z4043,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1512,(R u112 Z2415 112),Z3385⟩,⟨⟨Z863,Z4136,Z863,Z863⟩,Z1736,(R (R Z2642 u113 113) u123 123),Z3696⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3907,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u70 Z1103 70),Z2017,(R u63 Z2817 63)⟩,⟨⟨Z457,Z3984,Z457,Z457⟩,(R (R u27 Z1348 27) u59 59),Z2281,Z3158⟩,⟨⟨(R u70 Z679 70),Z4077,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u63 (R u27 Z1541 27) 63),(R u112 Z2477 112),Z3472⟩,⟨⟨Z898,Z4163,Z898,Z898⟩,Z1784,(R Z2697 u100 100),Z3742⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3927,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1153 71),(R u57 Z2083 57),(R Z2857 u127 127)⟩,⟨⟨Z513,Z4004,Z513,Z513⟩,(R u28 Z1391 28),Z2339,Z3303⟩,⟨⟨(R u71 Z729 71),Z4096,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1616,(R u57 Z2505 57),Z3566⟩,⟨(R u28 Z959 28),(R Z1874 u5 5),(R u125 Z2735 125),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1027 u5 5),(R u70 Z1940 70),Z2780⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3952,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1213,Z2170,Z2902⟩,⟨⟨Z599,Z4028,Z599,Z599⟩,Z1490,Z2382,Z3341⟩,⟨⟨(R u1 Z806 1),Z4120,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1695,(R Z2593 u122 122),Z3644⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,(R u6 Z1071 6),(R u71 Z1988 71),Z2801⟩,⟨⟨Z427,Z3970,Z427,Z427⟩,Z1312,Z2253,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u6 Z651 6),Z4049,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1520,(R u112 Z2462 112),Z3408⟩,⟨⟨Z873,Z4148,Z873,Z873⟩,Z1744,Z2674,Z3712⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3913,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1122 7),(R u112 Z2039 112),(R u63 Z2824 63)⟩,⟨⟨Z466,Z3990,Z466,Z466⟩,(R u28 (R u27 Z1379 27) 28),(R Z2297 u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4081,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u63 Z1549 63),(R u112 Z2483 112),Z3491⟩,⟨(R u27 Z916 27),(R Z1795 u100 100),Z2701,Z3756⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3931,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1163,Z2126,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z527,Z4008,Z527,Z527⟩,(R u28 Z1395 28),(R Z2353 u48 48),(R u112 Z3307 112)⟩,⟨⟨Z739,Z4100,Z739,Z739⟩,Z1629,Z2548,Z3575⟩,⟨Z980,Z1884,Z2755,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1037,(R u70 Z1947 70),Z2785⟩,⟨⟨(R u1 Z376 1),(R Z3956 u100 100),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1225 57),(R (R Z2194 u44 44) u59 59),Z2907⟩,⟨⟨Z610,Z4034,Z610,Z610⟩,Z1497,(R u63 Z2398 63),Z3372⟩,⟨⟨(R u65 Z824 65),Z4126,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1705,(R (R Z2616 u52 52) u59 59),Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1086 70),(R u71 Z1997 71),Z2805⟩,⟨⟨Z437,Z3974,Z437,Z437⟩,(R (R Z1320 u89 89) u122 122),(R u112 Z2261 112),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u70 Z664 70),Z4053,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1526,(R u112 Z2467 112),Z3425⟩,⟨⟨Z880,Z4153,Z880,Z880⟩,Z1749,Z2680,Z3718⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3917,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1130 7),(R u57 Z2067 57),Z2836⟩,⟨⟨Z474,Z3994,Z474,Z474⟩,(R u28 (R u27 Z1383 27) 28),(R u125 Z2305 125),(R u63 Z3231 63)⟩,⟨⟨(R u7 Z706 7),Z4086,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1562,(R u112 Z2487 112),Z3517⟩,⟨Z931,(R Z1822 u52 52),Z2707,Z3776⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3935,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1178,(R (R Z2141 u44 44) u58 58),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z566,Z4012,Z566,Z566⟩,Z1439,(R u112 Z2359 112),(R Z3312 u127 127)⟩,⟨⟨(R u112 Z772 112),(R Z4106 u100 100),(R u112 Z772 112),(R u112 Z772 112)⟩,Z1637,(R (R Z2563 u52 52) u58 58),Z3593⟩,⟨Z990,(R Z1901 u69 69),Z2759,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3861,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1054 u69 69),Z1952,Z2790⟩,⟨⟨Z391,Z3960,Z391,Z391⟩,(R u57 Z1234 57),Z2214,Z2911⟩,⟨⟨(R Z627 u69 69),Z4038,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1508,(R u112 Z2409 112),Z3378⟩,⟨⟨Z849,Z4130,Z849,Z849⟩,Z1716,Z2626,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3901,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1097 70),(R u71 Z2003 71),(R u63 Z2811 63)⟩,⟨⟨Z450,Z3980,Z450,Z450⟩,(R u28 (R u27 Z1330 27) 28),(R Z2273 u100 100),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u70 Z673 70),Z4058,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1532,(R u112 Z2472 112),Z3445⟩,⟨⟨Z889,Z4158,Z889,Z889⟩,Z1760,Z2688,Z3733⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3921,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1146 71),(R u57 Z2076 57),Z2845⟩,⟨⟨(R u27 Z493 27),Z3998,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u28 Z1387 28),Z2334,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z721 71),Z4091,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1586 u91 91) u127 127),(R u57 Z2497 57),Z3545⟩,⟨(R Z949 u91 91),Z1852,(R Z2724 u61 61),Z3783⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3942,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1194,Z2156,Z2891⟩,⟨⟨(R Z576 u92 92),Z4019,(R Z576 u92 92),(R Z576 u92 92)⟩,(R Z1453 u61 61),(R u112 Z2366 112),Z3320⟩,⟨⟨(R u112 Z781 112),(R Z4110 u100 100),(R u112 Z781 112),(R u112 Z781 112)⟩,(R u1 Z1644 1),Z2579,Z3603⟩,⟨(R Z1001 u92 92),(R u6 Z1915 6),Z2764,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3832,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1019,(R u6 Z1925 6),Z2770⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3947,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1204,(R (R Z2167 u105 105) u122 122),Z2898⟩,⟨⟨Z587,Z4025,Z587,Z587⟩,Z1485,Z2372,Z3335⟩,⟨⟨(R u1 Z800 1),Z4117,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u65 Z1679 65),(R (R Z2589 u113 113) u122 122),Z3633⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3873,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1065 6),(R u7 Z1976 7),Z2796⟩,⟨⟨Z422,Z3967,Z422,Z422⟩,(R u28 Z1280 28),(R (R Z2222 u105 105) u123 123),Z3052⟩,⟨⟨(R u6 Z641 6),Z4044,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1513,Z2419,Z3386⟩,⟨⟨Z866,Z4137,Z866,Z866⟩,(R Z1741 u100 100),(R Z2643 u113 113),Z3707⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3908,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1105,Z2023,(R u63 Z2820 63)⟩,⟨⟨Z459,Z3987,Z459,Z459⟩,(R u28 (R u27 Z1376 27) 28),Z2283,Z3178⟩,⟨⟨Z682,(R Z4078 u100 100),Z682,Z682⟩,(R u63 Z1543 63),(R u112 Z2479 112),Z3481⟩,⟨⟨Z902,Z4165,Z902,Z902⟩,Z1786,(R Z2698 u100 100),Z3743⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3928,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1155 71),Z2117,(R Z2858 u127 127)⟩,⟨⟨(R Z521 u91 91),Z4005,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u28 Z1392 28),Z2346,(R u112 Z3304 112)⟩,⟨⟨(R u71 Z730 71),Z4097,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1617,(R u57 Z2506 57),Z3570⟩,⟨(R u28 Z965 28),(R Z1875 u5 5),(R Z2749 u113 113),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3839,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1031,(R u70 Z1941 70),Z2782⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3953,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1215,Z2181,Z2903⟩,⟨⟨(R Z601 u5 5),Z4029,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1491,(R u63 Z2394 63),Z3351⟩,⟨⟨(R u1 Z811 1),Z4121,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1696,Z2594,Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3877,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1074 6),(R u71 Z1991 71),Z2802⟩,⟨⟨Z428,Z3971,Z428,Z428⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),(R u112 Z2255 112),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u6 Z653 6),Z4050,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1522,(R u112 Z2463 112),Z3412⟩,⟨⟨Z875,Z4149,Z875,Z875⟩,(R Z1745 u100 100),Z2675,Z3713⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3914,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1124 7),(R u112 Z2045 112),Z2829⟩,⟨⟨Z468,(R Z3991 u100 100),Z468,Z468⟩,(R u28 (R u27 Z1380 27) 28),(R Z2299 u61 61),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u7 Z701 7),Z4083,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u63 Z1550 63),(R u112 Z2484 112),Z3495⟩,⟨Z921,Z1800,Z2703,Z3757⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3932,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1168,Z2135,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z549 u44 44),Z4009,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1428,(R u112 Z2356 112),Z3308⟩,⟨⟨Z751,(R Z4102 u100 100),Z751,Z751⟩,(R Z1634 u92 92),Z2551,Z3579⟩,⟨Z981,Z1886,Z2756,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3858,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1041,(R u70 Z1949 70),Z2786⟩,⟨⟨(R u1 Z377 1),Z3957,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 (R u27 Z1229 27) 57),(R (R Z2195 u44 44) u59 59),Z2908⟩,⟨⟨Z613,Z4035,Z613,Z613⟩,Z1499,(R u63 Z2399 63),Z3373⟩,⟨⟨(R u65 Z830 65),Z4127,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1707,(R (R Z2618 u52 52) u59 59),Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3896,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1089 70),(R u71 Z1999 71),Z2806⟩,⟨⟨Z440,Z3975,Z440,Z440⟩,(R (R Z1321 u92 92) u122 122),(R u112 Z2262 112),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u70 Z667 70),Z4054,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1529,(R u112 Z2468 112),Z3437⟩,⟨⟨Z882,Z4154,Z882,Z882⟩,Z1751,Z2682,Z3719⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3918,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1139 71),(R u57 Z2070 57),Z2838⟩,⟨⟨Z481,Z3995,Z481,Z481⟩,(R u28 (R u27 Z1384 27) 28),(R u125 Z2310 125),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z714 71),Z4087,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1563,(R u57 Z2490 57),Z3519⟩,⟨Z937,(R (R Z1823 u44 44) u52 52),Z2713,Z3778⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3936,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1181,(R Z2142 u58 58),Z2887⟩,⟨⟨Z568,Z4015,Z568,Z568⟩,(R Z1450 u61 61),Z2360,Z3317⟩,⟨⟨(R u112 Z775 112),(R Z4107 u100 100),(R u112 Z775 112),(R u112 Z775 112)⟩,(R Z1638 u92 92),(R (R Z2565 u52 52) u58 58),Z3595⟩,⟨(R Z998 u92 92),Z1905,Z2760,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3862,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1056 u69 69),Z1958,Z2791⟩,⟨⟨(R u65 Z396 65),Z3961,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1235 57),(R (R Z2217 u105 105) u123 123),(R u57 Z2926 57)⟩,⟨⟨(R Z628 u69 69),Z4039,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1509,(R u112 Z2410 112),Z3380⟩,⟨⟨Z854,Z4133,Z854,Z854⟩,Z1724,Z2627,Z3670⟩⟩,⟨⟨⟨Z141,Z3904,Z141,Z141⟩,(R u70 Z1099 70),(R u71 Z2004 71),Z2813⟩,⟨⟨Z451,Z3981,Z451,Z451⟩,(R u27 Z1333 27),Z2276,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u70 Z674 70),Z4059,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1534,(R u112 Z2473 112),Z3446⟩,⟨⟨Z892,Z4159,Z892,Z892⟩,Z1763,Z2691,Z3735⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3922,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1148 71),(R u57 Z2078 57),(R Z2853 u127 127)⟩,⟨⟨Z496,Z4001,Z496,Z496⟩,(R u28 Z1388 28),Z2335,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨⟨(R u71 Z723 71),Z4092,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1587,(R u57 Z2499 57),Z3546⟩,⟨(R Z950 u91 91),Z1860,(R Z2725 u61 61),Z3784⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3943,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1196,Z2158,Z2894⟩,⟨⟨(R Z577 u92 92),(R Z4020 u100 100),(R Z577 u92 92),(R Z577 u92 92)⟩,(R Z1454 u61 61),(R u112 Z2367 112),Z3321⟩,⟨⟨(R u112 Z784 112),(R Z4111 u100 100),(R u112 Z784 112),(R u112 Z784 112)⟩,(R u1 Z1647 1),Z2580,Z3613⟩,⟨(R Z1002 u92 92),(R u6 Z1918 6),Z2765,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1022,(R u70 Z1935 70),Z2771⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3948,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1207,(R (R Z2168 u105 105) u122 122),Z2899⟩,⟨⟨Z590,Z4026,Z590,Z590⟩,Z1487,Z2374,Z3337⟩,⟨⟨(R u1 Z802 1),Z4118,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2591 u113 113) u122 122),Z3641⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3874,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1067 6),(R u7 Z1977 7),Z2797⟩,⟨⟨Z424,Z3968,Z424,Z424⟩,Z1286,(R u112 Z2250 112),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z642 6),Z4045,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1518,Z2421,Z3388⟩,⟨⟨Z868,Z4138,Z868,Z868⟩,(R Z1742 u100 100),(R (R Z2644 u113 113) u123 123),Z3708⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3911,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1110,(R Z2033 u48 48),(R u63 Z2821 63)⟩,⟨⟨Z460,Z3988,Z460,Z460⟩,(R u28 (R u27 Z1377 27) 28),Z2287,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z686,Z4079,Z686,Z686⟩,(R u63 Z1544 63),(R u112 Z2480 112),Z3488⟩,⟨(R u27 Z907 27),Z1789,(R Z2699 u100 100),Z3746⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3929,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1156 71),Z2122,Z2859⟩,⟨⟨(R Z525 u91 91),Z4006,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u28 Z1393 28),Z2348,Z3305⟩,⟨⟨(R u71 Z732 71),Z4098,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1621,Z2541,Z3572⟩,⟨(R Z974 u52 52),(R Z1876 u5 5),Z2753,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3840,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1032,(R u70 Z1944 70),Z2783⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3954,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 (R u27 Z1220 27) 57),(R (R Z2191 u44 44) u59 59),Z2904⟩,⟨⟨(R Z602 u5 5),Z4030,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1494,Z2395,Z3352⟩,⟨⟨Z814,Z4123,Z814,Z814⟩,Z1701,Z2607,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3878,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1076 6),(R u71 Z1993 71),Z2803⟩,⟨⟨Z431,Z3972,Z431,Z431⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R u112 Z2256 112),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z656,(R Z4051 u100 100),Z656,Z656⟩,Z1523,(R u112 Z2464 112),Z3415⟩,⟨⟨Z876,Z4150,Z876,Z876⟩,Z1746,Z2677,Z3715⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3915 u100 100),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1126 7),(R u112 Z2051 112),Z2833⟩,⟨⟨Z469,(R Z3992 u100 100),Z469,Z469⟩,(R u28 (R u27 Z1381 27) 28),(R Z2300 u61 61),(R u125 Z3187 125)⟩,⟨⟨(R u7 Z703 7),Z4084,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u63 (R u27 Z1552 27) 63),(R u112 Z2485 112),Z3501⟩,⟨Z925,(R (R Z1820 u44 44) u52 52),Z2704,Z3763⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3933,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1172,(R (R Z2138 u44 44) u58 58),(R Z2882 u52 52)⟩,⟨⟨Z562,Z4010,Z562,Z562⟩,Z1430,(R u112 Z2357 112),(R u112 Z3309 112)⟩,⟨⟨(R Z761 u48 48),(R Z4103 u100 100),(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1635 u92 92),Z2560,Z3589⟩,⟨Z984,Z1895,Z2757,Z3806⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3859,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1043,(R u70 Z1950 70),Z2787⟩,⟨⟨(R u1 Z385 1),Z3958,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 (R u27 Z1231 27) 57),(R Z2196 u59 59),Z2909⟩,⟨⟨Z618,(R Z4036 u100 100),Z618,Z618⟩,Z1500,(R u63 Z2401 63),Z3375⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4128,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1710,(R (R Z2619 u52 52) u59 59),Z3660⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3897,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1091 70),(R u71 Z2000 71),Z2807⟩,⟨⟨Z442,Z3976,Z442,Z442⟩,(R u28 (R u27 Z1327 27) 28),Z2265,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u70 Z668 70),Z4056,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1530,(R u112 Z2470 112),Z3439⟩,⟨⟨Z884,Z4155,Z884,Z884⟩,Z1752,Z2684,Z3721⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3919,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1142 71),(R u57 Z2072 57),Z2839⟩,⟨⟨(R u27 Z484 27),Z3996,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u28 (R u27 Z1385 27) 28),(R Z2324 u105 105),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z717 71),Z4088,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1582 u91 91) u127 127),(R u57 Z2493 57),Z3521⟩,⟨(R Z945 u91 91),(R (R Z1824 u44 44) u52 52),(R Z2721 u61 61),Z3780⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3940,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1184,(R (R Z2143 u44 44) u58 58),Z2888⟩,⟨⟨(R Z574 u92 92),Z4016,(R Z574 u92 92),(R Z574 u92 92)⟩,(R Z1451 u61 61),Z2361,Z3318⟩,⟨⟨Z777,(R Z4108 u100 100),Z777,Z777⟩,(R Z1639 u92 92),(R Z2566 u58 58),Z3596⟩,⟨(R Z999 u92 92),(R u6 Z1912 6),Z2761,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3863,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1057,(R u7 Z1965 7),Z2792⟩,⟨⟨(R u65 Z399 65),Z3962,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1269,(R (R Z2219 u105 105) u123 123),(R u57 Z2927 57)⟩,⟨⟨Z633,Z4041,Z633,Z633⟩,Z1510,(R u112 Z2412 112),Z3382⟩,⟨⟨Z858,Z4134,Z858,Z858⟩,Z1725,Z2630,Z3689⟩⟩,⟨⟨⟨Z161,Z3905,Z161,Z161⟩,(R u70 Z1100 70),Z2005,(R u63 Z2814 63)⟩,⟨⟨Z453,Z3982,Z453,Z453⟩,(R u27 Z1334 27),Z2278,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u70 Z676 70),Z4060,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1535 27),(R u112 Z2474 112),Z3456⟩,⟨⟨Z894,Z4160,Z894,Z894⟩,Z1768,(R Z2694 u100 100),Z3737⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3925,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1150 71),(R u57 Z2080 57),(R Z2854 u127 127)⟩,⟨⟨Z504,Z4002,Z504,Z504⟩,(R u28 Z1389 28),Z2336,Z3301⟩,⟨⟨(R u71 Z726 71),Z4093,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1589,(R u57 Z2502 57),Z3550⟩,⟨Z951,Z1866,(R Z2726 u61 61),Z3786⟩⟩,⟨⟨⟨Z315,Z3944,Z315,Z315⟩,Z1198,Z2161,Z2895⟩,⟨⟨(R Z578 u92 92),Z4021,(R Z578 u92 92),(R Z578 u92 92)⟩,(R Z1475 u89 89),(R u112 Z2368 112),Z3328⟩,⟨⟨Z786,Z4113,Z786,Z786⟩,Z1661,Z2583,Z3619⟩,⟨(R Z1003 u92 92),(R u6 Z1920 6),Z2766,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474028 ok2474028)
