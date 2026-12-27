import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2471313 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507192107241) (lf 155653) (lf 155653)) (node (lf 3422904355) (lf 3473779) (lf 3422904355) (lf 3422904355)) (lf 1564735) (lf 999917328870719638)) (node (node (lf 647185) (lf 140203706269886) (lf 647185) (lf 647185)) (node (lf 128105521160357) (lf 12080021511) (lf 128105521160357) (lf 128105521160357)) (lf 8412670172895966150788) (lf 139103053766813)) (node (node (lf 7822230218758660702340) (lf 3522847) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7583703087) (lf 139648178307096) (lf 7583703087) (lf 7583703087)) (lf 14698537163) (lf 1603336999258325028)) (node (node (lf 981886983952621714) (lf 3342663) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416622745) (lf 126459138850916) (lf 12416622745) (lf 12416622745)) (lf 6107603027) (lf 15973564586))) (node (node (node (lf 873787397950718084) (lf 9445818463007429755056) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894341157) (lf 3408255) (lf 55528894341157) (lf 55528894341157)) (lf 4228358193) (lf 136903762026649)) (node (node (lf 139273) (lf 3227907) (lf 139273) (lf 139273)) (node (lf 11745452195) (lf 16107044871) (lf 11745452195) (lf 11745452195)) (lf 127007486189767) (lf 69825364418591)) (node (node (lf 10671546515) (lf 3424553) (lf 10671546515) (lf 10671546515)) (node (lf 3557187603) (lf 117659824472116) (lf 3557187603) (lf 3557187603)) (lf 14832738507) (lf 1612349146651181126)) (node (node (lf 14832345243) (lf 3375445) (lf 14832345243) (lf 14832345243)) (lf 11584834534455803985946) (lf 14698569875) (lf 15906676941))) (node (node (node (lf 1237127) (lf 1153058409375531192) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 11275378728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13356277955) (lf 122610379350219)) (node (node (lf 10134659219) (lf 3244301) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 13422362641) (lf 15906218155) (lf 15906218155)) (lf 1477224663142154248) (lf 140202699612319)) (node (node (lf 119307280507029) (lf 3391797) (lf 119307280507029) (lf 119307280507029)) (node (lf 29140480991253) (lf 138550948364346) (lf 29140480991253) (lf 29140480991253)) (lf 7449731147) (lf 128108608659657)) (node (node (lf 4228112407) (lf 3342685) (lf 4228112407) (lf 4228112407)) (lf 846779546229620890) (lf 121510330785941) (lf 69826572574799))) (node (node (node (lf 630789) (lf 139104060407996) (lf 630789) (lf 630789)) (node (lf 15503515811) (lf 15436128358) (lf 15503515811) (lf 15503515811)) (lf 55531042054213) (lf 68725718605909)) (node (node (lf 46732801155093) (lf 3227927) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 16912449553) (lf 7449468967) (lf 7449468967)) (lf 8560226109437932765320) (lf 999920078052524192)) (node (node (lf 50031738740763) (lf 3473729) (lf 50031738740763) (lf 50031738740763)) (node (lf 828761849185206420) (lf 16644735060) (lf 828761849185206420) (lf 828761849185206420)) (lf 1712209) (lf 132506789159081)) (node (node (lf 2214846493) (lf 3539303) (lf 2214846493) (lf 2214846493)) (lf 8389107741) (lf 1540282755446358086) (lf 16040911055)))) (node (node (node (node (lf 548883) (lf 132507192074449) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 3449251) (lf 12013838499) (lf 12013838499)) (lf 8523341871) (lf 119311441764505)) (node (node (lf 9961593105864873607174) (lf 141304358969585) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123428) (lf 13422362631) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56629748359235) (lf 16980353229)) (node (node (lf 47830433718291) (lf 3277089) (lf 47830433718291) (lf 47830433718291)) (node (lf 7583703081) (lf 116559507521576) (lf 7583703081) (lf 7583703081)) (lf 5436448843) (lf 130307766132901)) (node (node (lf 4093878299) (lf 3457353) (lf 4093878299) (lf 4093878299)) (node (lf 16711622809) (lf 139653278580836) (lf 16711622809) (lf 16711622809)) (lf 5839151171) (lf 62129722662957))) (node (node (node (lf 303109) (lf 203416228479026) (lf 303109) (lf 303109)) (node (lf 95119098552483) (lf 3539327) (lf 95119098552483) (lf 95119098552483)) (lf 1441185969645944864) (lf 136903761928345)) (node (node (lf 1187977) (lf 3350935) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 16912449543) (lf 1417261) (lf 1417261)) (lf 127008023044291) (lf 14967070927)) (node (node (lf 1253401) (lf 3162411) (lf 1253401) (lf 1253401)) (node (lf 1482931) (lf 131953475846196) (lf 1482931) (lf 1482931)) (lf 15906513101) (lf 13208364209366475784230)) (node (node (lf 12684861589) (lf 3490133) (lf 12684861589) (lf 12684861589)) (lf 105016045559979) (lf 51132995624981) (lf 139104396091621))) (node (node (node (lf 40134926082057) (lf 208915598770236) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003282983) (lf 12483338298) (lf 56628003282983) (lf 56628003282983)) (lf 14161600707) (lf 121510733373595)) (node (node (lf 10403111059) (lf 3162383) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 14362001425) (lf 12684992677) (lf 12684992677)) (lf 128106595147973) (lf 14967087321)) (node (node (lf 101715631349897) (lf 3522869) (lf 101715631349897) (lf 101715631349897)) (node (lf 1387137825643986964) (lf 119860189937736) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 100949364644900102929465414) (lf 132506789404841)) (node (node (lf 10805829787) (lf 3514795) (lf 10805829787) (lf 10805829787)) (lf 4094124077) (lf 119311307415701) (lf 13503521126143398363182))) (node (node (node (lf 1286289) (lf 210015244632158) (lf 1286289) (lf 1286289)) (node (lf 26940786663461) (lf 2031749) (lf 26940786663461) (lf 26940786663461)) (lf 117111478853827) (lf 68725718556749)) (node (node (lf 86321931657363) (lf 3424537) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 92369177608216) (lf 11879702695) (lf 11879702695)) (lf 1663051) (lf 1153042465383121056)) (node (node (lf 87421711769747) (lf 3359043) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416606375) (lf 125358687682646) (lf 12416606375) (lf 12416606375)) (lf 12396716465226540220432) (lf 8855486620552901755048)) (node (node (lf 88521357631641) (lf 3285391) (lf 88521357631641) (lf 88521357631641)) (lf 103916399665325) (lf 1540282755446259734) (lf 140203773452495)))) (node (node (node (node (lf 1335429) (lf 141303419347121) (lf 1335429) (lf 1335429)) (node (lf 801734203301724323) (lf 3391869) (lf 801734203301724323) (lf 801734203301724323)) (lf 12819325103) (lf 136903762043081)) (node (node (lf 1302663) (lf 17249050873) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 14362001415) (lf 1400875) (lf 1400875)) (lf 56630151012419) (lf 9298154428528259072156)) (node (node (lf 10256777027746147745798) (lf 3309861) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 132503030833321) (lf 126455112319016) (lf 132503030833321) (lf 132503030833321)) (lf 5436448837) (lf 129757943210148)) (node (node (lf 6241394717) (lf 3195211) (lf 6241394717) (lf 6241394717)) (node (lf 136901614182553) (lf 139653412798566) (lf 136901614182553) (lf 136901614182553)) (lf 14430150867) (lf 68726792429613))) (node (node (node (lf 1351813) (lf 141303956185273) (lf 1351813) (lf 1351813)) (node (lf 125905692565667) (lf 1106053) (lf 125905692565667) (lf 125905692565667)) (lf 175926021586976) (lf 51133398278171)) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 10200743953) (lf 4094042157) (lf 4094042157)) (lf 8486466157489772093574) (lf 17114587351)) (node (node (lf 10330320810210796666888) (lf 3309867) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1532083) (lf 109963645616186) (lf 1532083) (lf 1532083)) (lf 8707854109071898132676) (lf 131407143297191)) (node (node (lf 1302559) (lf 3424599) (lf 1302559) (lf 1302559)) (lf 103916399583387) (lf 1531274456545771540) (lf 139104396091565))) (node (node (node (lf 6198790635083801870468) (lf 141304224653533) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 96218610196643) (lf 14228168788) (lf 96218610196643) (lf 96218610196643)) (lf 42336097181763) (lf 120410684874907)) (node (node (lf 14161240211) (lf 3293455) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 15301640209) (lf 1433647) (lf 1433647)) (lf 128106595147913) (lf 14967054497)) (node (node (lf 7969822186296669536392) (lf 3506491) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101716973740197) (lf 16644636744) (lf 101716973740197) (lf 101716973740197)) (lf 16040730831) (lf 136905372803301)) (node (node (lf 10671579287) (lf 3457381) (lf 10671579287) (lf 10671579287)) (lf 33539064504349) (lf 990910679573217428) (lf 16175194319))) (node (node (node (lf 1417349) (lf 1720444884026638398) (lf 1417349) (lf 1417349)) (node (lf 1333088032240467976) (lf 17046741118) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 125908377182403) (lf 14832853205)) (node (node (lf 117108525670547) (lf 3162395) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 116558433779736) (lf 12819226795) (lf 12819226795)) (lf 113813212455107) (lf 6913024067)) (node (node (lf 120407060603027) (lf 3490115) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416508055) (lf 138552827412566) (lf 12416508055) (lf 12416508055)) (lf 16174948559) (lf 16040960203)) (node (node (lf 725166411895472272) (lf 3408241) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100906021021) (lf 122609976631495) (lf 62129856946225)))) (node (node (node (node (lf 1597575) (lf 9445818464107210014896) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 3506557) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866527) (lf 16711885013)) (node (node (lf 1695903) (lf 3162371) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 15301640199) (lf 102815948431523) (lf 102815948431523)) (lf 98531217785703672605851654) (lf 52232909938719)) (node (node (lf 118207768879251) (lf 3260711) (lf 118207768879251) (lf 118207768879251)) (node (lf 1080961228892078224) (lf 139649252048936) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 7315497029) (lf 1892455)) (node (node (lf 85837127663781805736280084) (lf 3178833) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064422427) (lf 16913465468) (lf 33539064422427) (lf 33539064422427)) (lf 14698602707) (lf 16980517101))) (node (node (node (lf 188423) (lf 140754200363192) (lf 188423) (lf 188423)) (node (lf 125906229469349) (lf 1187973) (lf 125906229469349) (lf 125906229469349)) (lf 5033730115) (lf 12765570287955625000986)) (node (node (lf 1812127763) (lf 3211529) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 12080021521) (lf 7315365933) (lf 7315365933)) (lf 1477224663142154308) (lf 122610245099727)) (node (node (lf 1261025489527668744) (lf 3309873) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12550824083) (lf 125356808634426) (lf 12550824083) (lf 12550824083)) (lf 6376005711) (lf 127558852591782)) (node (node (lf 6375612447) (lf 3391835) (lf 6375612447) (lf 6375612447)) (lf 102816351084699) (lf 121510599237843) (lf 1957999))) (node (node (node (lf 368657) (lf 140754468831452) (lf 368657) (lf 368657)) (node (lf 127005338443943) (lf 14630821978) (lf 127005338443943) (lf 127005338443943)) (lf 55530505150531) (lf 990912328639266970)) (node (node (lf 46730922074131) (lf 3227925) (lf 46730922074131) (lf 46730922074131)) (node (lf 3154468903) (lf 16107044881) (lf 3154468903) (lf 3154468903)) (lf 128106595131529) (lf 17248788697)) (node (node (lf 32437673631771) (lf 3350935) (lf 32437673631771) (lf 32437673631771)) (node (lf 101716973625493) (lf 119860995244116) (lf 101716973625493) (lf 101716973625493)) (lf 14966972615) (lf 136904835899561)) (node (node (lf 14966579351) (lf 3408231) (lf 14966579351) (lf 14966579351)) (lf 4094074925) (lf 1761367) (lf 132507192058031))) (node (node (node (lf 1679533) (lf 140754603065566) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 10200743943) (lf 128105521160359) (lf 128105521160359)) (lf 125908377247941) (lf 121510733455565)) (node (node (lf 117110136316053) (lf 3522845) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 126454038577176) (lf 16040583343) (lf 16040583343)) (lf 13758980291) (lf 59930162520101)) (node (node (lf 120409073901723) (lf 3342661) (lf 120409073901723) (lf 120409073901723)) (node (lf 101167016493206) (lf 131956025983066) (lf 101167016493206) (lf 101167016493206)) (lf 16174948553) (lf 15973843146)) (node (node (lf 3422855203) (lf 3539313) (lf 3422855203) (lf 3422855203)) (lf 1135011022429913260) (lf 999917878962176198) (lf 1657386792662171696))))) (node (node (node (node (node (lf 286725) (lf 141303419363565) (lf 286725) (lf 286725)) (node (lf 6644129827) (lf 3506547) (lf 6644129827) (lf 6644129827)) (lf 4228341807) (lf 14564384981)) (node (node (lf 385055) (lf 141304359002361) (lf 385055) (lf 385055)) (node (lf 101716705222793) (lf 12080701492) (lf 101716705222793) (lf 101716705222793)) (lf 8412670172896167501956) (lf 14832804045)) (node (node (lf 7822230220957683957892) (lf 3178785) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288703017) (lf 98967321215016) (lf 3288703017) (lf 3288703017)) (lf 14698504387) (lf 13134568224772871192612)) (node (node (lf 1286173) (lf 3375433) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 131956697071716) (lf 16711622837) (lf 16711622837)) (lf 5704933443) (lf 1941613))) (node (node (node (lf 1089541) (lf 811091) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 3441023) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228358177) (lf 16711885001)) (node (node (lf 270353) (lf 3252619) (lf 270353) (lf 270353)) (node (lf 12550791339) (lf 16107233392) (lf 12550791339) (lf 12550791339)) (lf 127008023060679) (lf 12913148743045081579550)) (node (node (lf 14429642899) (lf 3457321) (lf 14429642899) (lf 14429642899)) (node (lf 3959840803) (lf 119858847760436) (lf 3959840803) (lf 3959840803)) (lf 15906480331) (lf 1612349146651181094)) (node (node (lf 10805813397) (lf 3391829) (lf 10805813397) (lf 10805813397)) (lf 11584825526706189451290) (lf 8043744303020015894674) (lf 15906676909))) (node (node (node (lf 1368199) (lf 2072701) (lf 1368199) (lf 1368199)) (node (lf 8412526040113757855876) (lf 12080021509) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 13624713411) (lf 122610379350171)) (node (node (lf 10403094675) (lf 3260685) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 13422960712) (lf 11879686309) (lf 11879686309)) (lf 1477224663142137864) (lf 140202699579599)) (node (node (lf 88520954912905) (lf 3424565) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363464594523139899412) (lf 139650460008506) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6375989319) (lf 128108608659625)) (node (node (lf 6375596055) (lf 3211615) (lf 6375596055) (lf 6375596055)) (lf 855786745484361882) (lf 117112149942421) (lf 69826572574767))) (node (node (node (lf 368669) (lf 1153060608667254972) (lf 368669) (lf 368669)) (node (lf 15503581351) (lf 16107044869) (lf 15503581351) (lf 15503581351)) (lf 55531042086981) (lf 51133398294557)) (node (node (lf 46732801187861) (lf 3277079) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 16912621692) (lf 7449600047) (lf 7449600047)) (lf 8560262138234951729288) (lf 1153043565163249824)) (node (node (lf 50031738707987) (lf 3506497) (lf 50031738707987) (lf 50031738707987)) (node (lf 846776247694688404) (lf 138552693194836) (lf 846776247694688404) (lf 846776247694688404)) (lf 62127843434569) (lf 136904835670185)) (node (node (lf 2214846489) (lf 3195245) (lf 2214846489) (lf 2214846489)) (lf 68723570810925) (lf 12617996332616565440534) (lf 16040911023)))) (node (node (node (node (lf 548899) (lf 141303419363537) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 3187075) (lf 11476983971) (lf 11476983971)) (lf 8523341855) (lf 14564384969)) (node (node (lf 1302673) (lf 17249067257) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 13422878792) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 47834058006599) (lf 16980353181)) (node (node (lf 47830836387863) (lf 3178789) (lf 47830836387863) (lf 47830836387863)) (node (lf 91882494582086001678942224) (lf 117659019165736) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5167996997) (lf 128108474179749)) (node (node (lf 6241361947) (lf 3490121) (lf 6241361947) (lf 6241361947)) (node (lf 101716973658265) (lf 131956831289446) (lf 101716973658265) (lf 101716973658265)) (lf 5839151123) (lf 68727060930637))) (node (node (node (lf 565253) (lf 1728691) (lf 565253) (lf 565253)) (node (lf 99517145063587) (lf 57349) (lf 99517145063587) (lf 99517145063587)) (lf 175926021685296) (lf 9150562459341049888920)) (node (node (lf 1319057) (lf 3416479) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 16912539772) (lf 3020251173) (lf 3020251173)) (lf 127008023109831) (lf 17114587355)) (node (node (lf 18143619768341) (lf 3195179) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550840499) (lf 16644472884) (lf 12550840499) (lf 12550840499)) (lf 14832738501) (lf 131407277777095)) (node (node (lf 14832345237) (lf 3539285) (lf 14832345237) (lf 14832345237)) (lf 105016045559963) (lf 46734814781461) (lf 132507057823949))) (node (node (node (lf 79790579942186610048679940) (lf 208915598639164) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628003266595) (lf 13422362629) (lf 56628003266595) (lf 56628003266595)) (lf 14161633475) (lf 122610245066955)) (node (node (lf 12013723795) (lf 3211535) (lf 12013723795) (lf 12013723795)) (node (lf 15906218149) (lf 14362484822) (lf 15906218149) (lf 15906218149)) (lf 128107132035271) (lf 17248805085)) (node (node (lf 6789122479188201341064) (lf 3359035) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464594523139899412) (lf 125357748158536) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027448523) (lf 136904835915977)) (node (node (lf 10805829783) (lf 3375461) (lf 10805829783) (lf 10805829783)) (lf 4094124061) (lf 121510330671253) (lf 13503584176538181550126))) (node (node (node (lf 1417361) (lf 210015244632126) (lf 1417361) (lf 1417361)) (node (lf 26940786647049) (lf 16912449541) (lf 26940786647049) (lf 26940786647049)) (lf 125907571876035) (lf 68725718556701)) (node (node (lf 99516071190675) (lf 3473689) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 98966247473176) (lf 12819243183) (lf 12819243183)) (lf 50033081278531) (lf 6913040483)) (node (node (lf 102815008792731) (lf 3391811) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416606359) (lf 126458199326806) (lf 12416606359) (lf 12416606359)) (lf 114912858317001) (lf 9150634525732254580904)) (node (node (lf 10805829789) (lf 3309935) (lf 10805829789) (lf 10805829789)) (lf 103916399665309) (lf 12617996332616565440534) (lf 140203773452463)))) (node (node (node (node (lf 1597573) (lf 141303419314385) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 3416479) (lf 1351717) (lf 1351717)) (lf 12819325087) (lf 119311441666201)) (node (node (lf 1433735) (lf 17249050865) (lf 1433735) (lf 1433735)) (node (lf 10994520702001000833058) (lf 14362402902) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687883331) (lf 1826911)) (node (node (lf 10256777031044682629126) (lf 3162407) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 797232803100295312) (lf 131952670539816) (lf 797232803100295312) (lf 797232803100295312)) (lf 6241787981) (lf 127558718357668)) (node (node (lf 4093878293) (lf 3244363) (lf 4093878293) (lf 4093878293)) (node (lf 1116994424494424216) (lf 16644964464) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 14698586323) (lf 13429734148748914294828))) (node (node (node (lf 1613957) (lf 141303956054201) (lf 1613957) (lf 1613957)) (node (lf 125906229436579) (lf 139269) (lf 125906229436579) (lf 125906229436579)) (lf 175925887369248) (lf 51133398212635)) (node (node (lf 1543675923) (lf 3547567) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 10201735192) (lf 7315267629) (lf 7315267629)) (lf 8486466157489704943750) (lf 14967038111)) (node (node (lf 1261025489527685140) (lf 3457327) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1466531) (lf 116560715481146) (lf 1466531) (lf 1466531)) (lf 1695823) (lf 130857454854342)) (node (node (lf 2214846491) (lf 3473751) (lf 2214846491) (lf 2214846491)) (lf 105015911276715) (lf 1531270608053633044) (lf 139104127590605))) (node (node (node (lf 7379382255801213173892) (lf 141304224653501) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11342766243) (lf 14362001413) (lf 11342766243) (lf 11342766243)) (lf 46734143692867) (lf 999920078253867210)) (node (node (lf 7748434236364146507923) (lf 3326223) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 15302008932) (lf 3288719399) (lf 3288719399)) (lf 128107132035269) (lf 17248805073)) (node (node (lf 7969822190145161576584) (lf 3522875) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103915996995749) (lf 138551887888456) (lf 103915996995749) (lf 103915996995749)) (lf 13893198023) (lf 132506789388489)) (node (node (lf 12819095707) (lf 3506533) (lf 12819095707) (lf 12819095707)) (lf 68723570860085) (lf 972894631594852500) (lf 16175194287))) (node (node (node (lf 1679493) (lf 1720444884026638398) (lf 1679493) (lf 1679493)) (node (lf 1333091880732508168) (lf 1187847) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 117111747322053) (lf 14832853197)) (node (node (lf 117110136283283) (lf 3195163) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 117657945423896) (lf 16040452267) (lf 16040452267)) (lf 120410416455883) (lf 6913024035)) (node (node (lf 120409073885339) (lf 3178821) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819161239) (lf 139652339056726) (lf 12819161239) (lf 12819161239)) (lf 14027432137) (lf 16040960171)) (node (node (lf 1335331) (lf 3441009) (lf 1335331) (lf 1335331)) (lf 139100905971885) (lf 122609976631447) (lf 62129856716849)))) (node (node (node (node (lf 1335443) (lf 8892402629997261095088) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 3539325) (lf 29140078370853) (lf 29140078370853)) (lf 17114325167) (lf 14564368537)) (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (node (lf 11611234467) (lf 15301927012) (lf 11611234467) (lf 11611234467)) (lf 118210990497987) (lf 69825364451407)) (node (node (lf 10671562903) (lf 3309863) (lf 10671562903) (lf 10671562903)) (node (lf 1466419) (lf 102266661453876) (lf 1466419) (lf 1466419)) (lf 7315628109) (lf 61029808365639)) (node (node (lf 10805813403) (lf 3211601) (lf 10805813403) (lf 10805813403)) (node (lf 32439015923739) (lf 17047683198) (lf 32439015923739) (lf 32439015923739)) (lf 14430134467) (lf 16175177933))) (node (node (node (lf 319495) (lf 140754200232120) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 10200743941) (lf 125906229502117) (lf 125906229502117)) (lf 5033746499) (lf 12765561280206010400794)) (node (node (lf 3422773267) (lf 3293449) (lf 3422773267) (lf 3422773267)) (node (lf 11879686315) (lf 12080783412) (lf 11879686315) (lf 11879686315)) (lf 12101424440460528091144) (lf 140202699612375)) (node (node (lf 88520954929301) (lf 3227955) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482805) (lf 126456320278586) (lf 1482805) (lf 1482805)) (lf 7449747535) (lf 130857387475110)) (node (node (lf 2080595991) (lf 3490139) (lf 2080595991) (lf 2080595991)) (lf 855787295844221098) (lf 119311307530437) (lf 69826572574823))) (node (node (node (lf 630801) (lf 140754468831420) (lf 630801) (lf 630801)) (node (lf 15503532199) (lf 15301640197) (lf 15503532199) (lf 15503532199)) (lf 55531042021443) (lf 999919527894007962)) (node (node (lf 46732801122323) (lf 3277077) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243499) (lf 16107315312) (lf 4228243499) (lf 4228243499)) (lf 128107668971721) (lf 17248788689)) (node (node (lf 50029859676187) (lf 3375425) (lf 50029859676187) (lf 50029859676187)) (node (lf 103915996881045) (lf 125358553464916) (lf 103915996881045) (lf 103915996881045)) (lf 16040714439) (lf 128108474212521)) (node (node (lf 14966841503) (lf 3424615) (lf 14966841503) (lf 14966841503)) (lf 4094074909) (lf 52232641470535) (lf 140203907735759))) (node (node (node (lf 918828892453732484) (lf 140754603065534) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447402121) (lf 10201653272) (lf 128104447402121) (lf 128104447402121)) (lf 7822338331541218279556) (lf 139103053766869)) (node (node (lf 117110136348821) (lf 3408159) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 131951596797976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14698520779) (lf 55531981545509)) (node (node (lf 120409073868947) (lf 3162439) (lf 120409073868947) (lf 120409073868947)) (node (lf 104465954029718) (lf 16644784218) (lf 104465954029718) (lf 104465954029718)) (lf 8855378520966094717072) (lf 15973843114)) (node (node (lf 6644080675) (lf 3359091) (lf 6644080675) (lf 6644080675)) (lf 1135011022429913244) (lf 999917878962176150) (lf 13577312605488510795824))))) (node (node (node (node (node (lf 286727) (lf 132507192107217) (lf 286727) (lf 286727)) (node (lf 11208532131) (lf 3539315) (lf 11208532131) (lf 11208532131)) (lf 4228341791) (lf 119311441764553)) (node (node (lf 647199) (lf 141304359002353) (lf 647199) (lf 647199)) (node (lf 128105521225897) (lf 12482723847) (lf 128105521225897) (lf 128105521225897)) (lf 1630279) (lf 16980353237)) (node (node (lf 7822230220957885309060) (lf 3211553) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62125695672361) (lf 102265856147496) (lf 62125695672361) (lf 62125695672361)) (lf 981897982156300482) (lf 1603340847750348836)) (node (node (lf 2214830107) (lf 3408201) (lf 2214830107) (lf 2214830107)) (node (lf 12416524441) (lf 16644866148) (lf 12416524441) (lf 12416524441)) (lf 5704933395) (lf 68727060930661))) (node (node (node (lf 73733) (lf 811059) (lf 73733) (lf 73733)) (node (lf 88255274378863047984037892) (lf 3473791) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228259873) (lf 14564270233)) (node (node (lf 401425) (lf 3260675) (lf 401425) (lf 401425)) (node (lf 12550758563) (lf 2031623) (lf 12550758563) (lf 12550758563)) (lf 118211393151171) (lf 12913288357382577569822)) (node (node (lf 14429708439) (lf 3506473) (lf 14429708439) (lf 14429708439)) (node (lf 3959840787) (lf 125356405981236) (lf 3959840787) (lf 3959840787)) (lf 14027432133) (lf 1612345298024710182)) (node (node (lf 12684894365) (lf 3424597) (lf 12684894365) (lf 12684894365)) (lf 11584834533905444192282) (lf 1744981) (lf 16980484301))) (node (node (node (lf 1630343) (lf 68726792364093) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 12080685108) (lf 1368103) (lf 1368103)) (lf 14161584323) (lf 121510733439179)) (node (node (lf 12013707411) (lf 3293453) (lf 12013707411) (lf 12013707411)) (node (lf 12685025453) (lf 14227767313) (lf 12685025453) (lf 12685025453)) (lf 114912455614661) (lf 140202699579551)) (node (node (lf 101715631349909) (lf 3473717) (lf 101715631349909) (lf 101715631349909)) (node (lf 1387141674136125476) (lf 116561655005256) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 7449731143) (lf 136905372803303)) (node (node (lf 6375858207) (lf 3318163) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 121510599237829) (lf 69826438291535))) (node (node (node (lf 630829) (lf 2089087) (lf 630829) (lf 630829)) (node (lf 8486285992611741450374) (lf 16107217008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 97926090784102505085681668) (lf 68725718605901)) (node (node (lf 83417800140907063963435012) (lf 3375385) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91277957943850287122169894) (lf 17046683665) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8560262142083443769480) (lf 1153043565163184288)) (node (node (lf 10404224882845128286226) (lf 3522881) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 846777897163456660) (lf 139652204838996) (lf 846777897163456660) (lf 846777897163456660)) (lf 62127843418185) (lf 9150666052579048063176)) (node (node (lf 2214830105) (lf 3309933) (lf 2214830105) (lf 2214830105)) (lf 68723570810909) (lf 1540282755446358038) (lf 17114718415)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419347177) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013854883) (lf 3219847) (lf 12013854883) (lf 12013854883)) (lf 69823216705583) (lf 16711885015)) (node (node (lf 1433745) (lf 17249067249) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 14227767303) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630151028807) (lf 139103053717709)) (node (node (lf 47830836371475) (lf 3195173) (lf 47830836371475) (lf 47830836371475)) (node (lf 97318524526761) (lf 119858042454056) (lf 97318524526761) (lf 97318524526761)) (lf 6241755211) (lf 130307497435301)) (node (node (lf 2214830101) (lf 3539273) (lf 2214830101) (lf 2214830101)) (node (lf 136901614280873) (lf 16644882534) (lf 136901614280873) (lf 136901614280873)) (lf 6107586627) (lf 68727060930605))) (node (node (node (lf 1122437) (lf 1720498) (lf 1122437) (lf 1122437)) (node (lf 125905424130211) (lf 1105925) (lf 125905424130211) (lf 125905424130211)) (lf 175926021685280) (lf 1794139)) (node (node (lf 1450129) (lf 3449251) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 17046683655) (lf 7315234859) (lf 7315234859)) (lf 7896134315035445444742) (lf 14967070879)) (node (node (lf 13745439023113) (lf 3244331) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170915) (lf 138550545711156) (lf 12148170915) (lf 12148170915)) (lf 15906480325) (lf 131407277777063)) (node (node (lf 14832607389) (lf 3359063) (lf 14832607389) (lf 14832607389)) (lf 103916399648939) (lf 51132995510293) (lf 132507057823917))) (node (node (node (lf 79791760533807327459983364) (lf 1711436585126035516) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10846892702916925472774) (lf 13422862408) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 945866985711370435) (lf 122610245066907)) (node (node (lf 14161207443) (lf 3244303) (lf 14161207443) (lf 14161207443)) (node (lf 15906349229) (lf 14630469649) (lf 15906349229) (lf 15906349229)) (lf 114912455614601) (lf 14967054545)) (node (node (lf 7969714099905612644488) (lf 3391803) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1387141674136010772) (lf 126457259802696) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14027448519) (lf 136904835915945)) (node (node (lf 12819112095) (lf 3391845) (lf 12819112095) (lf 12819112095)) (lf 8389107771) (lf 990910679573217476) (lf 16175194343))) (node (node (node (lf 1679505) (lf 210015244501054) (lf 1679505) (lf 1679505)) (node (lf 10920688686960707141640) (lf 16912523388) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 117111747289283) (lf 12839352759550854397980)) (node (node (lf 117108257235091) (lf 3490073) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 102264782405656) (lf 16040468655) (lf 16040468655)) (lf 1486230763086635074) (lf 6778806339)) (node (node (lf 120407194837147) (lf 3424579) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819308711) (lf 131955757547606) (lf 12819308711) (lf 12819308711)) (lf 14027448521) (lf 9150666052579047833768)) (node (node (lf 10805829785) (lf 3342703) (lf 10805829785) (lf 10805829785)) (lf 139100906021045) (lf 119311441748167) (lf 9372026984762097385646)))) (node (node (node (node (lf 1204359) (lf 141303419314353) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 3441021) (lf 29139809902627) (lf 29139809902627)) (lf 17114325179) (lf 136903762043033)) (node (node (lf 1695879) (lf 17249018097) (lf 1695879) (lf 1695879)) (node (lf 1342097980676988962) (lf 14630469639) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 56630687948871) (lf 52232909938767)) (node (node (lf 87421443301523) (lf 3211559) (lf 87421443301523) (lf 87421443301523)) (node (lf 1080961229026328720) (lf 16644374568) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 7315529805) (lf 129757741613220)) (node (node (lf 6241361941) (lf 3342667) (lf 6241361941) (lf 6241361941)) (node (lf 1531963) (lf 138554572243056) (lf 1531963) (lf 1531963)) (lf 14295916739) (lf 13429788191944442740780))) (node (node (node (lf 1105927) (lf 136904835801273) (lf 1105927) (lf 1105927)) (node (lf 99517413531813) (lf 1187845) (lf 99517413531813) (lf 99517413531813)) (lf 1597507) (lf 52232909905947)) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 11274616849) (lf 4094009381) (lf 4094009381)) (lf 1646665) (lf 17114587343)) (node (node (lf 1261021641035644936) (lf 3178801) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1466515) (lf 117660227125306) (lf 1466515) (lf 1466515)) (lf 5436465227) (lf 130857454854310)) (node (node (lf 2214846487) (lf 3490135) (lf 2214846487) (lf 2214846487)) (lf 105015911276699) (lf 12544200348022960848916) (lf 139104127590573))) (node (node (node (lf 7379454313395251101828) (lf 141304224522429) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127004935774371) (lf 14362386518) (lf 127004935774371) (lf 127004935774371)) (lf 55530236715075) (lf 999920078253867162)) (node (node (lf 1220629) (lf 3424531) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 15435874321) (lf 4228259887) (lf 4228259887)) (lf 128107668906181) (lf 17248805025)) (node (node (lf 7969822190145161560200) (lf 3277117) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103916265447589) (lf 139651399532616) (lf 103916265447589) (lf 103916265447589)) (lf 14966972619) (lf 132506789388457)) (node (node (lf 14966579355) (lf 3539301) (lf 14966579355) (lf 14966579355)) (lf 68723570860077) (lf 990909030104334484) (lf 140203907735783))) (node (node (node (lf 1417373) (lf 141304358887615) (lf 1417373) (lf 1417373)) (node (lf 1333091880732491784) (lf 1105937) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 125907840344261) (lf 16980353243)) (node (node (lf 99516339658901) (lf 3244315) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 119856968712216) (lf 12819226791) (lf 12819226791)) (lf 13893214411) (lf 1876069)) (node (node (lf 102815008776339) (lf 3195205) (lf 102815008776339) (lf 102815008776339)) (node (lf 104465954128038) (lf 125358956118106) (lf 104465954128038) (lf 104465954128038)) (lf 132505178579145) (lf 15906463915)) (node (node (lf 2617548835) (lf 3457393) (lf 2617548835) (lf 2617548835)) (lf 139100905971869) (lf 118211661586583) (lf 62129722499121)))) (node (node (node (node (lf 1597587) (lf 9445818464107209818288) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 3359103) (lf 55528357437477) (lf 55528357437477)) (lf 17114325151) (lf 136903762026697)) (node (node (lf 927837191354318982) (lf 3195139) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12550774955) (lf 15435874311) (lf 12550774955) (lf 12550774955)) (lf 127007083520195) (lf 69825364451359)) (node (node (lf 118208171548823) (lf 3375401) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959857203) (lf 109963242962996) (lf 3959857203) (lf 3959857203)) (lf 14027432139) (lf 61029808365607)) (node (node (lf 10537361557) (lf 3244369) (lf 10537361557) (lf 10537361557)) (node (lf 11584834534455804051498) (lf 139654889193596) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14430134419) (lf 16175177901))) (node (node (node (lf 581639) (lf 136904768684216) (lf 581639) (lf 581639)) (node (lf 6641602578041397330052) (lf 10201636888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5570617411) (lf 12765570287405265141786)) (node (node (lf 5570256915) (lf 3178765) (lf 5570256915) (lf 5570256915)) (node (lf 11611234469) (lf 12482723857) (lf 11611234469) (lf 11611234469)) (lf 12101424440460528091144) (lf 122610245099679)) (node (node (lf 84122774184073) (lf 3277107) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538661834789) (lf 131953878499386) (lf 33538661834789) (lf 33538661834789)) (lf 5302214727) (lf 132506789404901)) (node (node (lf 4228112411) (lf 3178845) (lf 4228112411) (lf 4228112411)) (lf 855787295844221082) (lf 119311307530389) (lf 62129856897103))) (node (node (node (lf 237573) (lf 140754468700348) (lf 237573) (lf 237573)) (node (lf 11745419427) (lf 15301910628) (lf 11745419427) (lf 11745419427)) (lf 46734412161093) (lf 1810525)) (node (node (lf 29139004497941) (lf 3162391) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468971) (lf 2031633) (lf 7449468971) (lf 7449468971)) (lf 8560262142083443769540) (lf 17248788641)) (node (node (lf 50031738724379) (lf 3408193) (lf 50031738724379) (lf 50031738724379)) (node (lf 846777897163571364) (lf 126458065109076) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040845519) (lf 136905372803273)) (node (node (lf 8191210140627843104918) (lf 3457383) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107765) (lf 52232641470487) (lf 140203907735727))) (node (node (node (lf 253969) (lf 140754602934462) (lf 253969) (lf 253969)) (node (lf 101716705222821) (lf 11274616839) (lf 101716705222821) (lf 101716705222821)) (lf 8412634141899923931268) (lf 121510733455517)) (node (node (lf 6641530511650192507012) (lf 3440927) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 16644243480) (lf 1450033) (lf 1450033)) (lf 120410416439491) (lf 1603340847750594628)) (node (node (lf 837756402579759250) (lf 3211591) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 104465551376534) (lf 138553095848026) (lf 104465551376534) (lf 104465551376534)) (lf 1728595) (lf 130857723052202)) (node (node (lf 2886000675) (lf 3391859) (lf 2886000675) (lf 2886000675)) (lf 1135011022429847708) (lf 972895731106496662) (lf 1657386792661942320))))) (node (node (node (node (node (lf 286739) (lf 141303419363561) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 3252619) (lf 11476967587) (lf 11476967587)) (lf 8523341883) (lf 136903762043093)) (node (node (lf 647215) (lf 17249067261) (lf 647215) (lf 647215)) (node (lf 6789194545579406164104) (lf 12483354682) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47833655337027) (lf 14832803997)) (node (node (lf 1237015) (lf 3244321) (lf 1237015) (lf 1237015)) (node (lf 7583703085) (lf 109962437656616) (lf 7583703085) (lf 7583703085)) (lf 1679437) (lf 130307766132933)) (node (node (lf 1946378261) (lf 3424585) (lf 1946378261) (lf 1946378261)) (node (lf 16711622825) (lf 138553766936676) (lf 16711622825) (lf 16711622825)) (lf 6107619411) (lf 62129722662989))) (node (node (node (lf 172037) (lf 679987) (lf 172037) (lf 172037)) (node (lf 88255274414894044026257412) (lf 3506559) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4094042145) (lf 16711884953)) (node (node (lf 663569) (lf 3285391) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 2031751) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007486173379) (lf 14967070935)) (node (node (lf 7895918115861830975622) (lf 3522857) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11289668610479358230546) (lf 126455917625396) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 14832771277) (lf 1612349146650951718)) (node (node (lf 14832378013) (lf 3473749) (lf 14832378013) (lf 14832378013)) (lf 105016045559987) (lf 51132995625029) (lf 16980484269))) (node (node (node (lf 1122313) (lf 208915598770268) (lf 1122313) (lf 1122313)) (node (lf 56627600613411) (lf 12482723845) (lf 56627600613411) (lf 56627600613411)) (lf 13624729795) (lf 121510733439131)) (node (node (lf 14161191059) (lf 3326221) (lf 14161191059) (lf 14161191059)) (node (lf 15906250925) (lf 14228267092) (lf 15906250925) (lf 15906250925)) (lf 119310502125765) (lf 9371950412022486253726)) (node (node (lf 119309428007061) (lf 3506485) (lf 119309428007061) (lf 119309428007061)) (node (lf 1387141674136125460) (lf 117661166649416) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 7449862223) (lf 132506789404873)) (node (node (lf 86441664369572614550798358) (lf 3342687) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094124085) (lf 121510599237781) (lf 69826438291503))) (node (node (node (lf 9887797121271134814212) (lf 69826438225983) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 2031621) (lf 1384489) (lf 1384489)) (lf 97926681079912863791333380) (lf 68725718605853)) (node (node (lf 83418980732527781374738436) (lf 3408153) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 17046839422) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443753096) (lf 1153043564894748832)) (node (node (lf 10404368998033204142098) (lf 3547567) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12819308723) (lf 119861129461846) (lf 12819308723) (lf 12819308723)) (lf 12396576851988690042896) (lf 9150666052579048063144)) (node (node (lf 10625473221738958618640) (lf 3342701) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 95509714816837451367415836) (lf 1540278906820018198) (lf 17114718383)))) (node (node (node (node (lf 1204357) (lf 132507057856721) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 3375485) (lf 12013887651) (lf 12013887651)) (lf 11732696719070832476190) (lf 14564384921)) (node (node (lf 1695889) (lf 141304224751857) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 14228185172) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630687899719) (lf 139103053717661)) (node (node (lf 10256524826167014998022) (lf 3227941) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 132503030849705) (lf 125355600674856) (lf 132503030849705) (lf 132503030849705)) (lf 7315497035) (lf 129757943210180)) (node (node (lf 4093911069) (lf 3162443) (lf 4093911069) (lf 4093911069)) (node (lf 136901614280857) (lf 138553901154406) (lf 136901614280857) (lf 136901614280857)) (lf 6107586579) (lf 68726792429645))) (node (node (node (lf 1220741) (lf 141303956185305) (lf 1220741) (lf 1220741)) (node (lf 99517413499043) (lf 1089543) (lf 99517413499043) (lf 99517413499043)) (lf 1441185969645944864) (lf 52233044189211)) (node (node (lf 1712273) (lf 3482023) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 17046757502) (lf 3288703013) (lf 3288703013)) (lf 8486430125394151096454) (lf 14967038159)) (node (node (lf 18143619768329) (lf 3260715) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170899) (lf 139650057355316) (lf 12148170899) (lf 12148170899)) (lf 15906611405) (lf 128108608413863)) (node (node (lf 8117414157133615939732) (lf 3408215) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648923) (lf 1531274456545771588) (lf 139104396091597))) (node (node (node (lf 110512261243017) (lf 1711436585126035516) (lf 110512261243017) (lf 110512261243017)) (node (lf 10847144907794593103878) (lf 14227767301) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1613893) (lf 122610245001371)) (node (node (lf 12013756563) (lf 3260687) (lf 12013756563) (lf 12013756563)) (node (lf 8707709976289488486564) (lf 14630920282) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107668906183) (lf 17248805081)) (node (node (lf 7969822190145161576596) (lf 3440955) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447603) (lf 131954818023496) (lf 103916265447603) (lf 103916265447603)) (lf 14966989007) (lf 128108608430249)) (node (node (lf 14966595743) (lf 3424613) (lf 14966595743) (lf 14966595743)) (lf 33539064504365) (lf 8117540287063797563540) (lf 17114734831))) (node (node (node (lf 1286277) (lf 1720444884026638398) (lf 1286277) (lf 1286277)) (node (lf 1333091880732508196) (lf 17046683653) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 125907840311491) (lf 12839492372788972978204)) (node (node (lf 99516339626131) (lf 3522841) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 109961363914776) (lf 11745452199) (lf 11745452199)) (lf 1486237360290627659) (lf 6778806307)) (node (node (lf 102814874558611) (lf 3457347) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819308695) (lf 16644751446) (lf 12819308695) (lf 12819308695)) (lf 132505178595529) (lf 9150666052578913616040)) (node (node (lf 10805813401) (lf 3375473) (lf 10805813401) (lf 10805813401)) (lf 139100906021037) (lf 119311441748119) (lf 1974385)))) (node (node (node (node (lf 1335431) (lf 9445818464107210014928) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 3473789) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866543) (lf 14564368585)) (node (node (lf 1433759) (lf 1157564759124410608) (lf 1433759) (lf 1433759)) (node (lf 11745468587) (lf 14630838362) (lf 11745468587) (lf 11745468587)) (lf 98530627489893313900199942) (lf 69825364451415)) (node (node (lf 10268893331) (lf 3227943) (lf 10268893331) (lf 10268893331)) (node (lf 1080961229026295952) (lf 138549740404776) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 6241755205) (lf 1062977070777794724)) (node (node (lf 6241624093) (lf 3440975) (lf 6241624093) (lf 6241624093)) (node (lf 34638710399003) (lf 139654083887216) (lf 34638710399003) (lf 34638710399003)) (lf 14295916691) (lf 16175177957))) (node (node (node (lf 73735) (lf 140754200363224) (lf 73735) (lf 73735)) (node (lf 125905692598437) (lf 1089553) (lf 125905692598437) (lf 125905692598437)) (lf 4765294659) (lf 12765570287955625001034)) (node (node (lf 3422724115) (lf 3178761) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 11275477032) (lf 7315234853) (lf 7315234853)) (lf 44535120453701) (lf 17114587295)) (node (node (lf 1261025489527685128) (lf 3211569) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12550824099) (lf 119859250413626) (lf 12550824099) (lf 12550824099)) (lf 5436465223) (lf 1071984270166769830)) (node (node (lf 4228128799) (lf 3359067) (lf 4228128799) (lf 4228128799)) (lf 105015911211163) (lf 1531274456545656852) (lf 9298240007367613317292))) (node (node (node (lf 237585) (lf 139104127525053) (lf 237585) (lf 237585)) (node (lf 11745435815) (lf 14630469637) (lf 11745435815) (lf 11745435815)) (lf 46734412128323) (lf 999920078253801626)) (node (node (lf 29138736029715) (lf 3490067) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449485359) (lf 15436226662) (lf 7449485359) (lf 7449485359)) (lf 119310502109321) (lf 14832836817)) (node (node (lf 1269787) (lf 3309887) (lf 1269787) (lf 1269787)) (node (lf 103916265447573) (lf 117661971955796) (lf 103916265447573) (lf 103916265447573)) (lf 16040714443) (lf 136904835899593)) (node (node (lf 12819095703) (lf 3359079) (lf 12819095703) (lf 12819095703)) (lf 68723570860061) (lf 990910679573102740) (lf 132507192058063))) (node (node (node (lf 1679517) (lf 140203773386943) (lf 1679517) (lf 1679517)) (node (lf 128104447402149) (lf 1187975) (lf 128104447402149) (lf 128104447402149)) (lf 125908377215173) (lf 14832853149)) (node (node (lf 117108525703317) (lf 3277083) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 125354526933016) (lf 16040452263) (lf 16040452263)) (lf 120410282221763) (lf 59930162520133)) (node (node (lf 120407194820755) (lf 3227973) (lf 120407194820755) (lf 120407194820755)) (node (lf 104465954128022) (lf 126458467762266) (lf 104465954128022) (lf 104465954128022)) (lf 16174948557) (lf 16040681643)) (node (node (lf 2885984291) (lf 3482023) (lf 2885984291) (lf 2885984291)) (lf 851282596235411612) (lf 122609976533143) (lf 1657386792662171728)))) (node (node (node (node (lf 1597603) (lf 9445818464106941382832) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 3383707) (lf 55528894308389) (lf 55528894308389)) (lf 1144019321196232862) (lf 119311307448473)) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 15436144742) (lf 102816082649251) (lf 102816082649251)) (lf 118211393167559) (lf 69825364418639)) (node (node (lf 14429659287) (lf 3408169) (lf 14429659287) (lf 14429659287)) (node (lf 3557187619) (lf 116560312827956) (lf 3557187619) (lf 3557187619)) (lf 13758980293) (lf 61029808136231)) (node (node (lf 12684861595) (lf 3342673) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051482) (lf 14698569923) (lf 16980484325))) (node (node (node (lf 1122439) (lf 1153058409375531192) (lf 1122439) (lf 1122439)) (node (lf 8412490009117514285188) (lf 11274616837) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 97322144410151951708749891) (lf 122610379350227)) (node (node (lf 82814444134824463330082835) (lf 3195149) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992683) (lf 12483436602) (lf 12684992683) (lf 12684992683)) (lf 1477220814650114056) (lf 140202699612367)) (node (node (lf 101715094462613) (lf 3375413) (lf 101715094462613) (lf 101715094462613)) (node (lf 33538661834773) (lf 16644522042) (lf 33538661834773) (lf 33538661834773)) (lf 6375989323) (lf 136904835916005)) (node (node (lf 6375596059) (lf 3277149) (lf 6375596059) (lf 6375596059)) (lf 855787295844155546) (lf 121510330785989) (lf 62129856897071))) (node (node (node (lf 368645) (lf 1153060608667254972) (lf 368645) (lf 368645)) (node (lf 127005338427555) (lf 15435874309) (lf 127005338427555) (lf 127005338427555)) (lf 55530505183301) (lf 51133398294605)) (node (node (lf 46731190542357) (lf 3211543) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 2031761) (lf 4228243495) (lf 4228243495)) (lf 7969930299079227113608) (lf 1153043565163249872)) (node (node (lf 50029859659795) (lf 3440961) (lf 50029859659795) (lf 50029859659795)) (node (lf 846777897163571348) (lf 131955623329876) (lf 846777897163571348) (lf 846777897163571348)) (lf 8781650092566125297862) (lf 136905372803241)) (node (node (lf 1318945) (lf 3506535) (lf 1318945) (lf 1318945)) (lf 8389107757) (lf 52232641372183) (lf 17114718439))) (node (node (node (lf 385041) (lf 1153061708313116862) (lf 385041) (lf 385041)) (node (lf 128104984289445) (lf 11275395112) (lf 128104984289445) (lf 128104984289445)) (lf 8412670170696942895236) (lf 139103053766861)) (node (node (lf 7822122132367603810436) (lf 3490079) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719401) (lf 138548666662936) (lf 3288719401) (lf 3288719401)) (lf 13893198019) (lf 1603340847750594596)) (node (node (lf 981871590655615122) (lf 3227975) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416622761) (lf 139652607492186) (lf 12416622761) (lf 12416622761)) (lf 5839167571) (lf 15839346858)) (node (node (lf 3422871587) (lf 3424627) (lf 3422871587) (lf 3422871587)) (lf 1135011022027194524) (lf 999917878962077846) (lf 1657386792527724592))))))
set_option maxRecDepth 524288 in
private def p2471313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28cc0158029004e28ac5338ca7148632bc53583dd069a24fc4a08943128e22d445588ad116228744ae8a15135221ac436842b1096177434f869705ae16cc044866d1192282c4de4caf820e329c5218029004e32b41a68349078a0f1c18d83bd148d32b64488ca98056009c4a388b1135232a451f8387107618645278cab8afe16ca654c9411156247c014802504e1329e194838306ed32961e6884a994722bc4914bcd94ce222c51a8a2d10fa21ec35b8bcc99431ae4280865a992711b42e64c698f6a01ea61ecc3d14ce294c0ef8107146a28b46508a6f192631a2650c1bb00ba0004515840702ca044c4798a0d11bd327e3498868993b1f5443d4c978952180264aca131421323e639893e987b294c53380030376041c02e80011456044c46f889f11e630f40b24c538c0e20f261ecc53147e323c52f839503be28d40148027004a324c64a8a43063a0d244a088ab123e30f264ac60d145a008c1948c3f07060ddc13182611929323e51f8719191e325c5374c9b8c0e20ea64bc029004e00943068c0914860c741a489411156247c1384c09805200941c1883b193209c46048a1c991f077c5168c698c1a222c35886e70bf617fc2cd854d106e132c2574c53870e314c52f825b0e9a0de463484a91745310601580271881314e38c8c8f14de0e1c1ca8029004e183464b8a4318a624fc45a8a1d1076326644a886b0f76298a64bc60d070e28b40118329187e0ddc12b8253192b107c5d386b30bf5323e0ef8a2d191d324e306888b0d621b9c2ff86e30a9a128c29388370e8a15ea61ecc3d04d932462c885fc991f183444586b10dce17ec2ff854d0b3620dc3b184ae914f164430186b10bf50a4e35e8600800706ec08382930006229a646c5931919245e3e78878800728fc1228029004e299c1c38c3f06f20dec521831b0662100452383c7069a25044558985122e000c52f494b8a06196a48bcc69005600943a68ba3090a127425f8a4a800701745198029004e000c0008a2b069a24fc45a894b135a0e7416c824d122a245c44f88a311e623340b38c4b011132363388654929322cc4a44c5f8c1a30da48cc8b5143a21aa453c293147e09140dd810700ba000c0008a2b0226237c471889f114e23cc48c8165049a0b7c16c8c8b14860c7462d893f116a252c62f4c8b86520dfc1bc4c898b66321e45889a8990b22ac4e68700990716cc640c9d113ee269a63fc9a918fb27244a34c7b930a31e650989a298ef0e3441e4c7597e22512639ca1f143931c6242873898df1aec3004c6d891a1c82635c6eb0e01303e42e83c110b61a2c2978c0e98d328b4011833506660082633ca33000628ac044824f119a3196503891698bf0f1c1ce43438f9a1cd2149c293048a06ec083805d146600a401280011456299c1a18275123a247c45a88ab143a25046328a4702ca0cc462f88f306fa14cc44f8401082a232c537808905c221aa632cc3f18b6290a629c31d06910d0e122842505a630fc521805d146600045158c530112232c44f88f302ca0c74213834318c70e74630c8b51295314e2998c5f18a6291a62fc33106fa317651a8a2d0826104404e4c5b863a316601480270691314e61f8a43063a109c1a188b5084a314a62bc4bf18ab31244924c539296109c1ce4c518e7e20da627c4bf189322c44c54c478f3e216a4bfc61d106d24be24a85e10a8e1c821cdc9b11412288a1ccca0712fd0a4e0dd82d905260e641cd8245020e017c02e8a3300060004515892f02ce311c5298c49068622d44d68c4b189b022462288ca9897161c34a84950bc10d0e0148027127e0d0c5218c3f14cd312616c805f000628ac1278c451229311e16c805f0006000451585d90226237c622c89f12560a52621c65d0c6d31062c085b2986b00ac0128c34925f0b6402f800311ee229c4978294987f0ca41c18378987b0c245318c3b8c1a30e63a28c37912a20da61ac4bf0a6e130a149c05f00ba000c0008165052623dc619c9e9125d30c618e83d3068930be49f8c2d943e275a615c52b00f530a62308700984f1bac37f4c259116308e313883a980f14846034c218b22181c2fd4c1f8e261c4429687ad00f5307638987110a5a11ea609c55b1825306e3f5855b013930661528780982f09543a68738982b1f343c04c1385f20272608c88910f1303e160807a981b148c32c4c0b93ae302650f891c980f148c42c4c0590560ebc32a4c038fb6221443c4c0193ee27725ffc0d50b612ff6109871497f70cc41de4bf988321b144404bf78b2e20b25fac17b0ca92fce20a83bc97e322bc4e84bef88c216ba5f6cbdf13592fae297877897d30ee44164be7876620b25f2c89d00192f8e45589a30b612f8606d85b097bf22d44d04bdd8e2a1c3c3ac823c978300341108bc097b716842cf802097b319fc03d4bd787e22eea5eac337067200825e9c77b0f020b34291807a97a310541dd4bcf8fce1dea5e6c7e70fca02725e5c8cb117f019c44f88be979322640064bc78a061dfa5e2c0e3178700345e0c0671132282c45e4bbf801a26645058898977b263c505899897771e9c3d2807a9773140435f8652976f1e145dac3dd10912ece25185f897630034044889d141a232a5d7c8cb01112eb64238bab915a28525d4c4430ef12e9e2cd859d00412e9608f85fc9747096c39c4ba184560d825cfc0f90ba5) (q (ReplayFast.packedGroup 6 0x197434285b7149d109e0148027084e0c241a68a63128a1d143a888af14be296c4e88ce28bbf00ac012891d124a22d44588a1d131621b42ef84be884b0094013813911d622bc4c48923005600a441d8d01070e292c51f8c35097e09c413a82ff091e319a211c029004a224444a888b14d6298c5378423084a290c6538c3f06520e0c4708401048a18645278cbf19720f1421389a3134e0d7445588af123e27441368ccb147d10960148027004a0f741a68cb51282100420384251156291c48f833106ee0df41c38245198923864458a6f112a298c4488a6b005600a40128ca7187e0e0c41e8401048a32ec51f82711812247c52f88ab0e7e27346814423912229ac01380250272239c47488eb115622b445789a312be248c4708a4319a2108a470c3dd19f5108e0148025194e30fc19483830802091441e842d078a09c41ae8277147d044e2cc8ce88007294c30681070006294c0898423149e34045258c410056009c01289a1134622d445589b711ce261409c84bf0986077c24285610bfe17f437486930d4e15f432e8d12884700a401380250b2230842fe8693107632b445788eb128a04e44538a6f11c2108c1a68d26995b16442fe8485005600944c484bf1a02292a470c48511c1313e22084ae91c300ac0128d0119c1044e529860d0225228e2038cad148d044e65b8c4f038210045298107145a28cc01180011456101c2048a4702260cc4653837711c20df452183871146091451f88cd1a2e022445a8d0d143a347452f8261174e20b2627ca530c1a313c65bc88b14dd313e5298003020e313c5278891112a29ac5318c41134222d450e89b7145a008c65b886d10d60f3434987b9148e17ec2be8599174e295c60c866109d218ea692c3831079310601580271881313e52981070b2230842fe8693090a3494525802b004a313c4364d278706290a692c6930b2200ac01484a314be21b450e88b51396224444a86cb14d6298c2e6847714b61bac3c287029a470fb44304d2182f60f0a68fc7ab00f5249e45989269a3b1f144344d1b9412248268ccc7313953436349869b1a1a17ea68bc029004e009448e893f04da10841a64d1591e6212a689c63914ad344650e88b513961c02687cc83185134362cc8a568007000c5334ce3805600a463548cb88ee1c3a1cbc7af19c5000e0018107119610046538397148523ce5d58942872f10040ab8cfb078a0e5c5fd8a46919723cc00181bb020e232a685cbab134934263dd8d078dd61c82682c6eb0e49340e52d87850e09334630c8cb9149d32c637587bb0e45232e01380250272239447488eb116a22b44578a1d12be248c4c48cd11962290c67d88cb1a0629ba661c25b0e6932c60158029004a30fc1c182451072330c1388cb11495340e0ab83c517e6291c1e38cb314852fce1988bf291970094013813911ca22d450e88e9115a257c4654cb3987e091465948cb919610c2668c157085a10c44658a6f110629ac66883cd082a291a465c05d14660004515886d10d61a7c34b82d7119534060158029004a20ec41b83870eba1d2c3ab8a3f14c6297c52d83090dd609d43808cff99ca247a67ec4a30e65316e12d8c8a91e701740dd80011456044c46f889f11e60594001810714ce316c2008397194e290c67dc029004e009409c834d19d6239a62dca6700ba06ec0008a2b0226237c44f88f302ca294c0018c5a99ef0bd404e4bdf97be287262dc027004a04e447388e9115622b44a0895f18b6290c67b8cf98c1a33c267bc42d079a22445354cf58e8a20da679c4850e4133c61c1883a99df33ac4ae4ced8a7621a2661c029004a1d8c6614ceb94262502620c5b3188215f452b8ce98d4e17ea673c98519cb284c4e64ce38f6201ea476c9c911d933864368a4b189f313c5134cdf8f7621aa66ec75d106d336e25185fe99b311cc2e648f1941623c266bc76318ed3356436854710d5334e32e83c510b933461e283dd079a290c5238ccf86560ef2465c08902ce232c666ca0d11e5332e014825b0472297c52d8cc98f0a309a030c061127d331e3a28264995317842a28868987b1f044344061916a28744364003987a000c0838061084a108c6544cc584da28fa660c3ed077932a62008029004e00945338ca714860d344a08ca91156222c48f8a6f04da101c51f8a47070e32b6198837680c3018461e80030376055c0838029004e299c6568a6b198232cc5218ca907ba0d32661c271147d330644a888b14c629bc65a8cc1148532d6014802707ba0d3449f8941196a250a660c88b14de2254531815700ba28cc0008a2b065230fc1c18cbf078a0f342138a4702ca31741e088f30a660a4444f88cb01121f0c43582e5144a27dc4994cbf911629bc44a8a630052009465b8cb9149e186441e8cbb147e09c41848cbd924610ac45789609977222c537825b0eb21d8c52f8a5b1496326424786eb144a30043924cb98056009c6554cb79342268c4d28cb5916a22ac4568a1d12ba2854435842b0fe22122656c1070052009c4488cad196a290c1a4834d06360c741e28a47181f28d40118c0e996b2244659c02b0052009c0128c3f070620ec30c8623149e292c2bf85b3134622ac48f898504e232c625f8a3f091e096c52f4caf8d6a26f25e6c571103926f63f288788bbb11e403d4061987a041c0ab8003179a29bc0dd806100ba) (ReplayFast.packedGroup 6 0x19741c18abb07ba212c50788b5143a21b42038de1957e377e198882c9bbb249c13a4ddb815602a408f8dd98712054a6ebc6850bbd3756199882c9ba70f143c1885a9b53087c61345df9b521ac42ef4dd18c2a32da6e7c7b910d1372e13487f89b831cfc3f64d9f8f061bf25d3c0af0152128c3a5861109c922be308883c8bbf2b9c6e08da9158e1a4c32e86c90d961a9c567858115be20ec41b8ba715ae33c455d85df115e0e1c55b48af95ae2b4c375821f1b3e2b6c3ae8ac308c230a44e888af134e16d40708dae9b3f099c56b8ad30dd61fbc3b487bb015e02a41c48ab301c221a450e8a23116a22b44d089db0b6a367c39045df8b021d4456d87bb07122acc07085df0b6137265118d479412276a5d3c8370b02023c53b8a390e961d3439f8ac3156e2b4c6a387831b960c6c4168d45174e1dfc1528abf063a37226e5c581106e1d2c561874d156e1cfc5698d470f06216c1e28dcb1b92373610f834518ea30a26e5c7830df2216c1e28cf115760d1449f8dc7916a371a6a3cd47043e37266788aba9a8f11846a387049b8f26dc50e863710d237162748dc38f721de26e0cda900da01a435386909b7f01ac51c8209047936f64d78a1313f936ee0708db987062aea6dbc57f091e11845f6c5e117da16ba6d4c6c91b522b7a6dacabb1b670ca44164da98d9636a441d4db1878a212a6d4cacb158e1a4c32e86cb1b5236be1c48ab2916322c44d48d7a9b5b15fc3ab873f15862b5c2478dab924235ea6d4ccf1157615fc0708d7b1342268c4d388b5115622bc4d6891f13a20e1c55b88371b4a17826d3c21f069936966d28ad70e961cfc3a28ac315a62b6c02ec049043e01726d2c485015e02a42478ac30eae137c569844f1b47087c6354da1861209ca6cfc44f090a137a6cec8b1136a17926cdc7df10f5366606a80e106be2aea6cbc2a70efd3656045806901a303440bf4d93811629dc06681269b2310541fb4d8f86121fe26c6c107194d362e3dc881a9b131aac3724d878afe16ba6c2c0ad0152360e1c38d3c9b0316840be4d7f870e0de26bec38d107135ee2bf85b09aef098439d4cc784c21ce24b2c67510b922ce459896484d72adc6bd80d5042602340458a7700d601a451c81291aee0ca4083835d078a0ff461f8377048a100420f8883107209ac09782730c320c2407f8adb0036331a135c13904d610a26bdc2131af30ca41b04d77826a01243118ac297572eac4e74d7587060ca41ae4d73891e1c926b8c45f0df935be22a8487097d35b62c4889a9ad7224c42c4d698b0616145e14d6780d228e41ae8365065e03fa6b2ca73146a027c06c80df1785358e0f280dd02652f960068915113b283444e489f913e116c5f24bcb979602226b0c0dd068d32ae0708caa9abf0c741e383449abb084c3c18c269ab7096c1be48bd917a019a6acc57f1aaf03842d84d5588c21bf26a9c40107752f2664186fc9137226c5e44d51891e17826a7ca19190e16c26a6c3dd1095352e07083469a93118437e8d47990216ba650c599194127ae04487c911a227144f54d45905a112c69b864510b1350e203886e931f282c4c743fb8886147c24043f987f601d41fc4d418b26195269fc85d10b61a3c1cb4d3d84b60a3269dc5990b221a4269cc7d904be1cd269bcc070a09340e2558d029a6b14ac23d4d338c1a2da2698c6230c1a2d1a697c52b090134b63ec881e9a5702ac0578acb0c1a1b9a694c04902712f663408bd89a4f18943734a4b89421cca4a0ca4b128132463048c909a331f343994d1788020dda689c82105da205a686c25306f126264fb89889a071f5c3994d018f061c3a67dc32b105933b6130837899d31b540a94ce1890a1cea668c4770bad332e164807a998b091439a4cbf8f76262a65dc389107532de1c7883a996b09141bc4cb3908e32666398a0e9847185441e40038f762462000ca670002000c51d8c118712308a519c7cf1821228e46e891c8003299c0008a43020e28cc4488895111629ac5318a6f196a10044514c67915625046184a4b9426247a519c003071228ea515c39b0bc1273650489b092432fb42f048dd943e26b22efcbdf10d100060008003147604461c78c228003000c51d838f0222000449081070052009446e889518ce298c51f830904ea24742ef88b5149628743a58c9914bd24860018a3b071e189c41e48dd8802329a000c00314760e3c0008111984a29ba02ec30904e90006529800314760e3c30a883b107a041c0008a2b0222329c61f88dd0802091444d890300b906d661689ca80bb000c02e8a33005200946338a3f04e2247c49088ab115a27344af8c4114c60c2421881b503cd31063a287511882297a656c1df02a5319e3ac874d14b6297c6718d19193131066718a5a986b15843724c0f84721d543884c098f3221624c5c48f0e41248e2c9882c8007000c53348e184721d54469c7970e2122a629c8cec8e07271c213c0891152234a212c3d3073d108e4eb8a1f1305000e08380030216108c2128029004e18645278cb3148632e44d389a9115e22c44e88947069a0d241e283dd078e0c6c4128a6b148e28d401580290046303c42d885d03421e0c297807b0e061ed452d4425884a077c6788a43005600a40138025107620dc6808387149628fc2138275123e249445588b11282268c4c5834d09860f742b08a6b0dd2))) (q (q (ReplayFast.packedGroup 6 0x2aec55f870f1bd60cac4d6c645105926964d689d7143a179c393886b020e09142008407157e0cc41be43519c7209ac6da80af015228e4036865d0cea19c45718ac70afe2694561862309ca139c24e844f090220f471e8350934b36d42dc826b0cea2b8c3388ac70afe38e42ec808d00d629dc047865d096a2fa43e68adb1c6e2b4c70f86d9107a0d4450a8a09134a2f6c6d74351947229dc1a84e1f815e02ac51c8a770dce189c559883917b626945048a1506a3211c3c1871106a2387a5edca3914ee16c42d780e1089e2f6c55d4e378f0a38da71ecd0b0b5d38ee50489a497d31ccc256801f0b3e140c3c0865b17d20a9a45ac88b116938e61358db50cba1cfc3a2874b15a62b6c56185e315c61e143388ac70afe38de23085af175b2eb44d24e359412273a5edc71306a30d441198bdb105923a650488e89b6b09ac33a8db49c5b38b45124db595962b7c13585990cba19c43068ac71bb62acc5718db51c670f740708d4d142a28244d28943068e209c2d84df38f0a34246f988469c6328544c3ca09130d22b630288ac9c5f16646d94e2d98021c8248bc88d122d38ae067817c91571e7c4554e298b3220b2713c3dd068d355637587851aa938963dc877a9c4711842db4e21863620b270fcd4d1575178e33a826b8b7202bc055806900da09ac2f186911c1a2b7a2f1c6850bc5384e24785e10e42378660089b29b8f37244344d458a0a1de25eace131429276e3e6881a8bc716e4057826b01561b9c56785e30cba276c5658adf0b0e2b8c569806b00da22544458adb0f6e2b9c3c28697108e371c50749db8b2216e4057826b015601b43738ae30bc62b4c51c8a770cba2b7c44a888b18422b6c57385f90f0a12144238a15141e28445048a1f1426276c50e895d1a122b5c5d384a917aa11f455f85d3080e0f34060886b085600843dc8309156e1d3412a873497ab164451c8a7709522f522f1c26b0b7202bc05586e71bfa09ac6a2806900da1a4457185e30b7219746f08ade9c3b284c5088d4c9c3701241384bd597aa20b26f0c591015e02ac37388951bc2308270cc7b910d5385620083749bc32b6c70a8de09c2f1cfc39a4e15880e32945078a1f143a21ac3dc87bb15ae1cfc39a83711079178e2dc80af04d602ac37385e31bfb190c57345e3959e01a40368d450d2219746fe85e29c2728244d885e09c23380456b4dfd878a2b2c34b8ae300d601a44258a0f143e2874436840115be0ff41ff83311bfa329c6c9882c8bc72b2c567869700d201b46a2869115c619742f18a21142628446528abf0662353455d8adf07060d7c2e0882c8bc721b42008407157e0cc42f183bc9a8b351456f4dcf815e02ac3734d459a8a373a707ca250ffa27d64fb89f49c1b22443734dcf811a01ac51c808f00da1e7c3bd87790a0a007c221844b054e33ec5ee4d4584d616e4046808f1b9e2b7c3cf8d450fda1cfc705c891106d35160358069011e220c42d887d19e20fdc1d483a71a8a1dfa704c32f1059381e282877e9b9f09ac2dc80af0156373a702c7531195373e44986e69acf16442fc426b8b721b641358d2b9a562b7a63ec2390e861c4a4d4c9a918fa0d1a42bc40710d509ae36c8acf0b7201ac0348a3900da19742c38adf0c32189c3118ac70d222b0c1358ad308c216bc4d089a7143e27dc4d689b713ae28744e88e0515ce1a5c2f086371b6e12142748ad71b9e1ccc39d88350e9a098455b823f0ef21e0c42b8705043e359c55d4e0590f21ee43ef8ad71c07123c6834e018f76123c6d6ca2b10d109ae56f806d00d2186434886231586189c5598ac7159e161c36c865d04d62b9c34b8e0115762acc2ec808d011619741c18329107236b46cc83ed105a107c6c98ca69c0303846bd8dad1342287c4d68a1d0bc212142478ad71b9e1cca135c6d900da01a456f86190d2216e443e86231586189c5598ac704d6105455f4df587da311a6cbc01b003e168a135c65d072a365c6bd89a31352284c4e488e7123e25744a3826b15760f1c6f1c31d068d09ae1c188390ea21d6456d8ab70612012413582749b2f0234035808f01aa038455d838306520d7c1b08857046635146cb4dd78e861c3a466c8cd0111369639e870e916b1f7c43c48ad8b222eca455c82b0a062f1c1dc865a8c87222c56f45df854a0f0a2e3c7850df916e636585c706522b7c2ef8cf10b7220b22e3cdf51bae01ac0348abb07fe171c55f8bf30662190c2f1cd951059171e6eb8ae307ba2b7c2ef85c715b6378c56586930cba329418e8a0f1422285445a88ab115a26b448f895d1286273c30c86710d9620dc41d8acf07120e1c2c3834715662adc1848da5086604ac2f14dff81aa0d1a6fec0ab01520e3c3108de69bf715f44164df98f061c426fbc5951059171e3658dd715c637d432e80af015a01ac0348adf1bee1d143a8875f15ae2b4c55b86eb0b8e37e450a88ad139e1f3c43d881d082a1e0c1fe8da90dfe2aec1098d748b8f177c6eb8ae3078a0f7455d838319e20ca42e3835e9bef02bc0568df69bf302bc056884f0f061f3c40e4df78f9e207a6facde30bbe023c04586710d8d37ce6168a0e9be3286c4a483449bdf28746f6ca1f13dd37ae56d808f011a1e0c3c28ad30e7e37a63f687789bcf03e40aa4de59932212a6f1cadf0bbe181c6f186cb1075378e2ef86b115ce375c57185910d26) (ReplayFast.packedGroup 6 0x228650388a0921f281c48748d9940e23624c8ca0d13c525c6506899092572834495490d941a2432494ca0b1251244e50589129277282449d48fd941223f205fca09017d25be50989fc91ff284c47f496d942626e24a6ca13129924ce50f893291f3287c47c4967943e26da0e3c967038d06664b3819892a7259c4a948ef92ce23ba47dc9c911f523564e488d4918f2724463496b939226ea4b4c9c9136910fe4fb843e85cb27dc1724829940a20a249eca03105124ee4ff8828926727ec4144901940220a22a4c9970a9110fe4b7843e91ff25ac21f48fd92da10fa47dc971087d23e64b4843e864f24f419348d792760c9a172c93305c9071e48081c691ab23fc0e348d191f6071a467c8fd038d066647c8198817f235405f48c791ae02fa044c8d10111230e467808880cf231c03348c19182019a452c8c300cd0036452800c914322840064dbd8dd636f272ec0451cb922660148898907f0e4441f4e5b808a396a735c3331cd533061958cc09837011460d430b814a0c2a0f3c0a303cd039e01380e6844f00a411342238052088a112c0290449043e01c810e849b00ec126424f8076093a24bc03d092d126601e849888cf00ac2334465805611922b3c0a70acd0136012804c809700940254569814e15a2072c02701c922be3ab88ae9d4b0af47524ee7815a3b9a6edc6151bb5313e0228c4e9a6b00cc69a4d858e9a3612697c0331a5d12ce02284b2895b011425644b1808a12c2257c045095d11fe019847e80ab00fc02a457b815e15ea07ec02f01f90406017810081ff00bc07f4103805e040a189c0ad06250c5e0568316863302b418c41f1815607c2028c03f00a1014e01f80529827011460941278082049a23dc03308f504160178104862b02b418a42438062090a132c04304c91206019848088fb00cc23e44838066120a120c031048108fe018823e847b00c411e4ea7805e3a9a1fdc03307f53ba63ac883c91331bac37886f3001a089444c8a0b12153b9e15d83149dcb0cc47364ee380f20ffa770c5010ca53b7e280877e9dbb12ac39d4edb9bde21aa76cc5010ef13b5e25b87f69dab14043f087789da7013c2724ed18a02157a767c5990bf13b3622087389d971a4c3704ec9809e0552638c24518e13b1e3b987109d8b0d144a1ca0912853b0e34b8b589d8311d438b4ebf8f421de428f870e9d7b07541de4ebb8f361e7403d4eb99776216a75bc29d0775232646480889d6b13d43bc4eb38d6221f2758c3e510953abe0ca8346918b019c4e288c49d5b1a5c2c385e09d57183441d4e799cf21fda44ec89d001925de50389769d530a8c1dd4975941a25d24d8ca091362179241fc7630c5220fa753c0c3033a040a752c20704813a8e106820b07753a86314883c9d3f1f7c4404e9d8f72220274dc2ef07853a663dc87329d2f1d8c308883e9d2b0a941dd4e93889e1c02748c46b0e1d3a3e24d85f89d1b1aec4404e8b890a158426f4e898eb220e2743c785109137b63c28e7a93af37b44eb4e858ec622ba741c76310793a062c38b589cff15842724e7d944621a273dc7f91cf3212473bcc9513e139d623a870e9ce70f0c1dd819f17a539c63cf877a9a3f1eb468f497b941625ea737c6ff0e0a1bb42324e6d84b60dd2735c26106f939a62c9867b10ba3504733c653059a067c603807a9ccb075c0ed8c209cc71a844364e61904a38b44354e5f8612101c21540d1866220b41dd83c10826034272ec4ad0a9a156c40d4e5b8826304a72cc68f0d1a01ea72bc6890d1601ea72ac07700f20fda729c1db083d39461b0835d035203fa60ecc1d1c9f00cc3894d498dd63522726c75f1af927f64fe88289c9708b43884c7b98f612fa673cce7097d33de0218cf69c831f3c7204e498fba105c43d4e47805e00cc2e94e458b022fba66ec61119b9390e2cc86549c83222435888789c7f164430385d09c7b1074362887c9c73087c6f58da89c3f075c3004df3833e1962464ca0b119137ae63a83449b7b1c840da86fc9b5f20a46de85e097d300bc01985d497b710544404a1d84360f6418f834491c7022408788cf13d2238a50cc31d068928462d789dd99021c024e8c41506f9273e441887886a309ac33a826b0ce20d424d2c3090ffd268e32e8ca486b30d6438948b186121ff21a8cae31b6a0d4456b826b0b7202bc055865d158e15fc4d286e70c4e188c5598ac3091e273c56989d115b6277450e87270e42091437886f31346284c4d785e714222b9c43e8107082a30fc55f8abb194a03844588a189423091450e857f015e02ac37386271566188c561848f139e2b4c70f88351346284c4d78a210bce21ac083840106f5268e4d18a110b5e16c4423845d0f1a359250ec7b90f7621e457349dd8afe023453b89d913ba284c4fb89a3136616c42f380d501c2041c55d8c3f06520e0c41c83610eb208cc13249d195ae15fc24789cf15a602bc05687510f2e20824e7c0af015a1bac23085af1342268c4d38a1f142627dc4eb898513a21c8425f8d550f72012456d8ab70ebe207a4d2cdb506a22b5c2ec80af015229dc047865d0db2222c44a8ae715b626945618a1d15a61bac3c28df3108e121450a84df1412113c4e786fc943b1d5c27384e508d612ca4d2c35115ae2b9c56d87bb1b6a15fc135865d091e37cc56989a5143e268450785af108e3534652844f0f06)) (q (ReplayFast.packedGroup 6 0x2a1c416500f89d21e02806cc9910d9402e0dd80b902cd402616d8294a00f0c741e98d4d1092146c6319003031606541cf9005868e250c4a750038cda22944df5001802e26ea7ffc01713f9318e18e8c629ffb07dc1558294992318246484ffb975621227fcc0b30b1617927fbc2131f15324608f837719220dec19983350b9a11040214f919f222eba7fac94711da04d27f9c4770b993fc650c83cf1fdf08545e14fed8b1602e42f24feb88e217327f4c31d079e0d1c45280b51fcf23dc0b34fe59bfe17427eec31d07a63f8c66a8a231442250c64a894d1f2e0f3c6a6839f0cd23f7447888bc9fc70c741e988c3119223dc7f18d4d109219a433588bd18c70f3c1568c63127d3f8e18e8a15141e250c6308fdd073d3f861488e249fbf166430a8f669fbb0c747cb834701b6059a5f0c58517c13f6e60089009fb31bac6e64ca98d3e32a27ebc69f1456347222bc8c908ae2eba7eac46317953f4e59487bb164d3f4606f81389f9f217442d87b517b13f3623084be9f971d1c67e4457917a115c44e4fc98dde1bb444e4fc7878e101c18e893f128e33ac6308c73190e25741cf839d10d621b4216842b037e0b742a38185060623245d78427120622f466689c703ce059c35180e10b1635ec28b85b29f8b160c2c2889c9f87113c3894fc184160a9a7dfc79f0e213ef62bf8b729f7726a46bd4fb986660cd44fd4fb784c212ac7c94fb588c216ca7d9c0a1014a09d27d8c4610b5e208c6144faf85ae0b8413744578b06115c2d74fad81b616ca7d5cf9b15953ea623087049f4f184479a4fa58eae20da7d1c71514b93e863cf8a5c9f3f1e7c42c4f9d85361dea7cdc57f0bc93e662bf893a9f2f0c741e88f9581c60d1a7c9c019002a010a7afc7130e1e08147af4f91999a24ac14a83a3016a059a7c7c92b175d3e363cb8f869f171e8c38a4f898092130a7c3c73d0e213e163cf8b889f071e7c5694ef5843e1c12733c85d10b2399c32a4df38cf621643cf8df29cd33dec1cf4df38cf6217442c82cd0b262fa47348df3035201ec603865901863bd26f9c2cd0b2619ec5f485d10baa1874296847d00f6110c6f94f81859208f27bfc6f317613c7e32f8f1e9efb185465d4f7b92a628a27bcc79f0e290f3e18e83ce8b570d2441185ab0e013dde4c488ea9eeb31d41a44f738e7e1c4a7b8c5830b0a226a2c7c58f11413dbe3478bba9edb181c41b4f6b95aa2a745e54f698b2218247b3c11f0bf53d962c6896e9ec709241238bb09ec31c4c3878f5f859608f27aecb151e962e4a7a9cf530ba13d6e08f8376879f0f3c7acc21b06893d5e13a827303ea093a7aac79f1eaa396442c4f558f6a216c16482bf0e2a1dec3bf84710aae34da7a9c5cd01aa1c1c1a383c510c53d4622782130e253d3e1cd88689e9b22cc5144f4b861210aa7a4c96f1e8f28844344f458ab612b27a1c73f0e653d0610d88bc9e7f03dc2eb4f3d8c4232ea79dc16317853ce644e88df021d3cde30e8f358e9620da799c3890c5220ea798c53311912b3e5678019002a005c4db4f2f927e2962796c31d12dd3c6e78d81649e570e2441c4f29848a09ca793c33304c93c964b78a209e470c74790c8291292296278fc4630b5d264e27688a113253c76203806114b13c6e6668bae9e3325c42764a59878e296278bc2970ef93c5636186c500313c4e2a7855909c93c461528e729e1f012413a4f0d9a3e01ec785c4790e293c2617982f704213c1e12f873a9e0b0a9475d877a9e073aec3bc4f018136155477fc78114260a9a77ec7470e653bee02280410bf93be62ac84b29def101c4364ef583aa05f2727c0311c9d3bce018802f06c13bc6403880d0ef13bbe0ec81269ddb11a426f4eeb865a20b2773c35f06ca0cb411f405581520152752c5d3035617325fbc32f17ed35160918376955f0aec3bd4aab888611b45474aa79a9a211c3c28b2495471cd439d84cf0edd2a7e1e9878515062a6e4798848952f0104021837a95270114021873a951f1de450987b6951727f41058374941b081c5064a878ef61c441078a0c9507087c6184a7f87122bda53dc36106be0b2411f4a778b26140c27d864108fa173253ac61d14db1d2c41e4a59863a28e610f83449463140c2264a2d8c3a287e3ab883c94271de41608780941b0af411e4a0b975211e46a24a09843a309a010ca650041280e52a8a029403294450049ff94da27fa4feca6913f927ee53889fa93ef29344fb49e9948a27a24f1ca3d13c5272653089c8938b29744e249bb948226ea4dcca49137126de52c89b6813b28e404e49b5947226d24cbca37132d00fe016803e806b28bc01a495980462562503c0311d4928161738ee680ab00b402a4051805a0142029c02d00a50136050804c80970284025404d806e0132025c03700950276518809c8033006404e4017802e027200ac01501390086551802094072a4c0104a01951e00824ffcaab004127f6553802093f72abc01049f7951600824f4ca830041278e53d802093932a7c01049c5953600824ddca7f004126e65438020936f2a5c01049b594ee00824cbca750041024e0498020812302440104045808a0082021c043004100fe01f8020806b00d40104959945a008204ac09500410106020802080cf25640334089938a022245dc9c51175230e4f488c2914b27a4452400d93d2003246bca0711ad) (ReplayFast.packedGroup 6 0x23144f2894315061e4a228c63521322e4c6268451080e2b745528a6707a60c7434b8fdd16de2854307860312862bf46a58b6088a3101c56e8aa514ce0f4c18e8e69142a283c4a18c6118e63f8c6188347073e103466a8b61042a06fc2288bae9cd3101c56e8aa514ce0f4c18e8d4d200e19ac3348fe3127e352c7348afd0d42183c5b74f5d8d3e2dba626c40717262b745528a6707a60c747ae869b0d3a3f7450a8a0f128631846398c31079e0e74206821518993f7634e869b07a60c746a690810c5e1994333839f117e254c5d78a2908193d765c98add154a299c1e9831d16f63d7450a8a0f12863f8c1a38b6101aa3ed27aecb9315ba2a9453390071fc6256c7ae4e6987a60c747ee8fe91cd210327f1c3d3063a3184639839f081a33540df8fe29fc31e143fb4e31873a3f844354451919a2b745528a6707a6185c30d8b5115fa035c81e88a10f16159422888491c623e2284ac51b20932314824410f8afe036c0874f53941e259c31b4c4592a6286a31ac395212a18d458b8b1311223d4c3498c450c1a188c585869721a22c327c8c5b31f1f321c49e4c458d26224453e8ab5063a0e548648407078e2c3434d869d0d2e2c2c7c88b090b023e3c49f8ceb18c231cc499895d073a1034101842b175e0c1c6224f8f96160f1c18e8f8f068d424e180842a9ea70c7420383c710da288c4a18f530c4e18645748d4b16113e3e0708f7d15d13d4e1e38407063a21b451488b31446250c4488347085a03540ef8f1d1612038465d8ae89e3b224434285d70dd21b8c2a78525106e134c2bd4635a12a0c7478e863515522b845ca8407078e424a31ac693063a0e5444886351f1e189c30c860d0c4643447a98b5715e60f1c81d8cef1a95434633a885910ba395416683f7033e0694867c6570dca152c2bd4f8f8c6a2244349839521923e3c866cceb211f257481d4f9191221a148558c211f2204ec3714f9191221a148558c210dc603040d180fc9f1f3d4c448831d1f223e3c866908f078e29646a58b691efa2bda866c31d078e29641a38b6901aa42aa7c7c69d0d360f3c448831d18a2101c1e39039143225744ad8215129a31cc1ce840d10d61eec14a8a9d15aa3e3a865c91912b53e468468407207231444ad800316ed3d4e18e86a10d3e1a5c54a8acd080e0f1c81c895f12ba256c4a1894d18e628641a383cf073e103410a81871f2118d618e8aa114c62b641e386350c4e18643068afb16be2db46a586971f8d18d61e3840715b22a844488693063a0e548648b790d361a7434b8b6d1ea624fc6758c6118e625741ce839f10d610ac31a82dd060624cc5d7820318893d4e4488837078e0c7452c8b831ea62d7c6a58f7d15f5432633a86e310b22174863c1a5059a0fda862ce3f0ba61a0c861c4c92183110423e4fb58b2619c42e8470381c23ed2351c7030d453c7684a8f1d212e2e5278ed0971e3942b6223855309593d4e34285911ea5421e6a389cd210d3c76448831d072a101c1e38f1d10da2e0c5118943068e43043138619215943065328adb19762bec0708b5f1be63d5285fcc7f0b65425684a8b14a17b26642b350bb8d661abc7c950b981aa16ca84ac31d2129424e8499038a16f2fc448050b5843e09c2859c0a7014a1ff2206c40d0f8621aa634c7b318d142c67d9821f15a1373e0d186e88b7316e46e750af805e00cc52886850bad16e605580af0b721ba2856cafb01c22d7a855c685215316442e850a7806200cc7bc50a5807a00e42f350a38cea1a9c37150a18ace427e033899ea13b118c3c38ef4a12b42645528add080e425284dc8b3207542665c99097880e40e47a6886ca12b3d741e3909392be25744ad8943129a31cc1e78a1920af0e7c82b839ca12322cc81c508f94b22d6a846ca5916e9422e07085b2a113185c33885931fe52ece3058bb29ebb0f1c7ae5087891e421639088230bc1420e3a2883ca03b0ccc80e508187aa41fe3c688489b9732c43c28dcb184d41f615b88488f9327b43e4410f821e179283dc6131ecd41e637982470e4541de2e690758886147c23e4e6f92ea22fc10e8e6ea0e71954838d01b0ba941be3a088caa0db0a541ce506b891e12e2834c5810b5d413e243904ea0cf164430285cca0cb1bac5c850638c121742830c5930cf61742811d02303cd417e47b8931178e1dfc27d905304260d2c06d85a902ce24ec041905d84060a52802c31d0cba18bc71f839f01aa401282dc943068d41663148a1ea0af33544358215037e0b7462650558a3e1962829c7110e2a1d5c23d48f391e63532828c8f3068d38b63e2848d1c5a3472827c5890bc10c16182878d0ff141364fa87faa09727342f5504993ca1e4a823c8dd1305411639f883ca087041c7cd50418afe1782536c62914d9376608f86151bb140fe3088bb2995b041c656503d9ac20f3c45f503b880e40e61e38f4aa04b4094329503788ee1d4c81ac7970e1d40ce38a9031941a1dfa817ca0d0e2140b62d083351059143631c850d0c7940ae276863ca053043c2f54ce1848a3382813c049097d40960ea8658a047230c484502184c61cea80fc1070269407612e8374a037067406180fc87a30c741e84eaf8f3e21821e8c3d11d5d406628d88bea02f0f1c1cf4d61863a0f446b05015800a0a52809c3d510920ab41ce4a098f222822808cabb002a006400b89e8950f)))) (q (q (q (ReplayFast.packedGroup 6 0x11843fa869714e244e4524832913d20f1c88347f58afe11842d789a71312328c5f880130022003c6db8a610e9a1d1419489bb004227a40248f89043e3bd43fa8274a27735442f08a61090a44ea8a0c57f063624f46438d59227f0ca45224fa1802601cc01886f51f42414a89eca5d0f3e414a89dc369106a1ce289cc88310fa273c17c84190fca027289bc72502163d8a89ac7b910f229c2899c785004131fe1a28c7f0b5d3f660098011001e1d143af875d139226ec7ec8a4ca263038c897c46308b62f0a896c0130022003c65289b9065635344f44fa38f061e147d1512b9266283a894c329224f0cc41fb51258fce21ea891c82b0c0e391a427c79107be213a854c603215144863d187a100f5447e1c7911d81f20d7a88dc3c506c544662f38de19bc21c9288bc75d09cd4456224854d0965444e2498495176144461f983f500f530ae42d885907e60fd46154ccb90b6216438881ad1995443e1f783f11cb201ec2968858a21b37cc33d885d10b20fbc1f8852d00f5442e1e183bb21f30b2487c510982e61962883c57f220b0384881c9a90b6544062bc84e4a1ff110425950fd8af21ba287dc587127543e60cf83fea1ef0ef415f83c2a1eb0f7471c50f383921b82878c2390e2143be1ee821f21c5439e3c283091442289464a89f521ce1ffa876cd8f21d733944f84e6f8ace39bc4cd50e987c2079421950e78f0a21241ef83e1079a211c8728513010a14d429b853b0a72400c45e8d8f0b0e23c44f989f1139a25b431e8165017217aa872c849108e0f841ef85132141438e71a89430dfe4386412834494ef164c7da86712036195453b86589e3b1a1442c885d059a3c7403d852921bf1b7c37481cf03e13c760d281a91e3943761c18c3f06ea03042098126a16f11842c08dcba16e1bf2671c2390f461e841ae8361035201ea5e0c6ef063e24ea4ebc3dd069a426c4bac2191781176e2ec8725048a0dd41bc841d024d10861f1879110910ac6377831f12dd07163c286eb0f76372c43581c50e4227646a38c9513e6212421087f8838b1eec6e5886b13ae100443486eb0f0a00f41588543038a27cc4f88e351a8e325461386fd19c632c44238849086e091428b8197056a3b5c4ba897d092e176c86e49758a2e09140fa840112ea2274232858521bb24ec56e831b067a2ae4869c38306e93b5e01e90d2838b1eec6e588690a860ac401e886b13ae0714375878521661fdc46489991dae1bf45f88a17108e144c2b34ed78a8614442b34dcb8f761bac3c28a231442289471a8d47192a27d461386fd19c632c46e58847109242cc15a81f50a2e065c4628911176a088a158c7bb0dd61e1415888691446289471a89f51dae1bf2158c48f0f7643743dd878521be1fe41588ce313962fc46398a1710d6108442450df807a1eec375878513e627c44f78e35192a31cc61386fd19c6211c424886b056a117c0cb89d721a722fc86950dd8dd61e148598ac913e627c471a8c950dfa3554423844f158a19742c890db8c061732158c03d0f761bac3c287f70ff2159425b86fd13962fc46398a1710d6211c42489d721a6065c15888be93af1eec3c282df05aa32c44eb87f8a1b30f4c33090d7868e435663f85b0a1a7150c868c1c5175d43362c484870bcd432612d83870515426e06b8321068d42661ee89431c6a0d341a280dd01ae209418f86ff0e021e3c3c88455178517762e885d3035a177282fc75b009e138a81ec47320cd40be00b80190081405634d8d1ca00f00bc01985d6a00b17f42ac8c4e9fbb0d2463a8c6a9b4b11e46d24dad814e02842618ac098c71a5c5b44c4d8b0218e242fc0c101f918d644986750f32217a101c63505ba2c4c2038a7d156a0f4c18e8203162a318c436840d10d633543dc87bb162231341e988490f061e14587877b0e7e40ba631c5a5147e2ad41e9831d144628844a18c95129a35344249081073a0e7c33086690cd61e0c3c28291161a2294462905f161d2a1e34b8b0a840729f451f8ab507a60c745848b1504064014510840d10d633543dc87bb16222a1c626ca15141e250c630839d073e06fc04489311ffa30c2543ca7d147e2ad41e988491fba1e0c3c28b0d161e164c39f8a86840728fc55a83d3063a21b45118a21128632544a68d4d109242041ce839f0f161e140c588c520062444318893b040608941a244518f82122c6d641fb83f6089216ec63508a2313416e840718c540161e9831d192a25346a6884921023f741cf878b1fc7062c8014c63a00e4014631903d1fc6256c81d4fe39a9a19ac8408669118a24c41e98661063a31846398fe3073a103480a4c63a07a401c631503d863a433462c5007953e0f4c568900715aa1cfc81d895f12ba250c64a8c311092084c6fc50078f763b6c8594c6398c6401684d8a1a98c70f4c6a690070d2e3f745469005152128ee070813485bb31342038ad914c62a8451d83d3063a40f41e9831d1a9a2124334866b18c6231445f89e50f262a0c49f8c6118e60e741cf886b19aa06fc16e8baea0af036c7f84a3b95b22a841e9831d147640f650a8a0f128631846398c31079e415a51dcb5f15b2298c1e98d4d200e1a5c8028b6c8003009c012800118b23fd451d4c4da12e31327f4c7850ffd39a6378893a989b0f4c18e8a6315b2101c4368a23144232544a68d4d1092404c1cf818b0a36) (ReplayFast.packedGroup 6 0x21248e0cc9512b946fe4fa8d8ea37b192c28251bb854e1e028dcc26506f946de364837506fa047c1c951b5922a09328d8c2df236146ce0ff81f5068946c6169842a8987130c8d7c4bf0a6e15a288dca450d9200bc018911aa35b114c5e1513f806600c489f51ab8cea30228d4c3ed06c5469e22d85aea29b1ad48a651a58cc2212a8d1c5810cc216c27acc3d91eb146861ec8345233f0abc215519d878a0ef28cdc90f044946662a187209c3b38744ae519785de1dea8cac2a3082e0f0a8c9c65d0dc540363308697201a35328c8c3dd08553fbe10d8fee9f2b0f6c7ca518f8d3e122c2f0518d8f721a4c43c518b8e9a20f28c4c45b1141461e4368cd50d45461615183c2935303844d48d58a307004c008800f078a0f744ff889110b945fe3ae917e9f43004c008800f0eba1d2c7d04cd3843e334a83fc3e320fd46062b28bcaa2ff00cc01685790c16139a8bec5930ba925564528954a2f72804723c6070b22391a8bcc0130022003c30686270c4629544f18a4d08c2441a857c0130022003c5008619215d45de3348846a2eb0b6446451738b02038486c517180260044007865d0cea26dc8b7c5810b6145b63e0869f10e1063e218818f085545ae4438878a2d314442898d86a2cf45942168191031a35ea8b2c197032635ea8b1c3ad054d114634f8450a2c31aac43e515f879a21228aec0db068d3e8e01980311f45456e151877aa2b30bc43c046f7992a1bdc42351578b5a0d227e5c7cd1f951bde63c896f0dee16ba8aac6b51805453635b809c8d93004c008800f0d9227f289fc7970e2944f67b8890b0445258e62489628d931b2489f5123930e130a51cc6ed0dde226a364c00f0022004c51c89ff11221b2285fc071005a00c43fac28b051e0ba418a46c98d921fd46d1c60d106d1fd60078011002628e44ff86c9224601cc01887f52279334e2308c290692208c85f4c7f8026004400787450ebe27246d189ba8feb1fd452686c922462944230800f0022004c51c89ff063631fc3a689c90dd645344f180e119a61bf43c1885910b619741e29153935216da669c31b13a627546438949068e334c2db51518cba21728a6c6151bd70e4441d4c7f8fea2934364912314a211840078011002628e44ff831b1376087c63f89d313aa321c4a48345078a217432e867520d226da63fc21f08c20c6c77a8c290f06208c42c885b0cba0f1463f47f5801e00440098a3913fe1b2430887570ec61d2c41d8a5d1376272410f8deb13aa36a43c187f510b544b6184826e9bd71b248918a5106362524896834894730c6c0098011001e28e46f589f70eae1d8c3a5875d14ba26ec4e4802121eb1e1487a4deb9472453452e8deb224f004c008800f111622545388021038a1e145da8a61142a1d347ecd0ef137537ae893883b07ba1b248918a51229a29742308a390636004c008800f1fb200843c291510e9a26ec10f8deb1de945468a684b51472453e1c38768a29b449c51c86c92246004c0088073001e00c4829873f0eb21d443c189c9137600848a6883b0026004400789bb07ba0c2489d8a7106ce3aca8a6c88b14e2452e1ee9143861244ee3dd8e7aa24f18343644fa19f42008251cc6c9006600b451c861109ce20dc893883ca25b03848a151278d9220ac1b586d30bf528e63648a39128a251c5f88c87224e44b45208387226b183441e512d9c9e2974364912314a22934230821f0e02208c2d95127949a28e44a18a15128a2fc47278a5d0d92448c5288461063628dc51780130022008c00780e101b6038c51e8615107a0e444dd83dd225a3bd46e686690f22389e37686ef178528e67278a5d0d92448c528831b002600440078e2701c228f430a883d072226ec1ee8a389c4f0c6c71346c98636004c008800f14aa1b244ff913514a20ca44f4912713c6452c52e913b14ca22548a688370c46293423083dd220d453607080130022003c3a2875d0ebe272452689bb043e45241a4514b8022003c009832913d244d4528912713c6295436489ff063600cc01887130eae1cfc3ac8a4d139226ec8a48d4b07a60cc44dc5149891e0124070857f128a24fc4a3898911ba321c47684c11aa216c469485610d2619748a3c1df228b1b9441786e0a27700440078013065227a489a8a51224e278c07086c913fe0c6c3c2913b15372a6c1a35141942a21227facff5069144ee007801300221b244ff832907ba27a2893c389224d44e63a88fd914b9449e3138011001e004c19489e90d9227fc41d8c25107a22545388021066229248938202a26b20ac894c6191c8d449e3ac874d14ba3e860e289c88d9301c403788910d9244a442e48b5843e0c24871895f08551fd61a7807100de449a364c89114aa004c008800f0cba1a1452891391f42297436489f70c463cd44e486eb0026004400783892282278a364c68514a22954448800f0026004433a89b722723e8452e857f0cba11842d789a111ba1fd441b86c922761a5c538836710f91fd652a868514a244e47d08a5d0cba22d434987f4916b44e432e8a550d0a2944448800f0026004433a89b71f42297489a8a61116a29c434b87f58fea450e1c48a3ca26b15fc23085af134230b4375848f1b6e1c8434b9134a27329543428a51001e004c0088675136e19744488073006220ec31386230d92278c526913d10720c6c0098011001e)) (q (ReplayFast.packedGroup 6 0x26ec04e91d707060e244f489e3043e1c7c5008619215e401c4ff865d1a9a285484c90ef13ee1e1403789d78af2299238fc013001e00c48eb83890e3e02742d289d70b4526de083837c8e3f004c008800f148a26dc38f8a01225227f238fc09d14aa00bc52e80130022003c4dd803114a21c7c4e989d5190e25245348383071227a44f1821f01c235641a6865d2305294601880130022003c48f8a6907060e244f489e301c23bca38fc02f14ba004c008800f137600c438f821f18e91c7e009800f002229444f1802f14ba027452a858713761bac38c8031146e28bc0118c6b1852116c4fb8a690706188c4f4806f01c215842bc8ef3004226bc4ec89f1061224bc7d1826f0ffa3d8c38f81090bcd3e8e0858fa2838f058420281c69f471a647cd4a51802600440078e9b006129160098011001e00c45228a5113ae3a6e1c489fc93af004c008800f00623a6c4eb4e4f8dfa143c27749d78026003c00889e3013a29544dd8031005e29744f4839301c23bcc4c28a7113ee188c4eb4a71891e118481349d78026004400789bb13d2278c0708ef313e226140188393013a29540178a5d0e32275c010830900de15843fe87ff0f721eec3c28a7113fe1aac4e7406f80de00cc016801309ce137c41884b31df2026472749d7806600b44eb911697d315e488b4a458ce22fa204ec0130022003c018809d0b32291453886a71f463a6c009800f0022278c4dd802f14ba27a41c98e470c1a29442fd85f901c2041c2428ef311ce276409a8d09009229948bf89f69de700bc52e821f19ca33ac6d48c6b069a0d2415c83db23a1291604e8a45082a1aec43e80130022003c44589fc948b02740098011001e26ec0188a4518e9292636c8654948b29240178a5d14b229a4009800f00220c743758a451c8e29446e689f70c2200c44a28c010c5a28dc51780231de63f1c5384ef38b3200bc52e86eb0d7617e42fd848506de3a743904a45878e446a04ec0130022003c4dd89b7013a29240178a5d0dd63bcc8ce8a449de700bc52e80130022003c52c831d127e24cc534858122f538e60f280df03311b261e3831d1c7102760078013002226dc0178a5d137600c403886c90802105404e841114e20c4c8ce89e9043e3bcc61389d313aa2fc45348c871292285c1c48e47176a278c52889ff01c20d348b891829de70044007801313d226ec018878323ae0e2472389e314a203847798a2110d61ee43dd8a65112a2f32779c581005e297410f86eb146e008c6728c7919d625bc63585b1069a146422d866307b23bca364c00f0026004438c803100de45e40bf91e10d9231d674d8a448d93004c008800f137600bc52e86c918ea36a28f0c00f00de1c648bc817f002600444db80310f0646744f486c9128e321c53483891c8e278c52880e10b02468c2d889ff0cba477e4488858a33b003c009801100623a6e1c189fc8d93004c008800f137600c40178a5d0d920cec10f8e9b0712391c4f18a5101c246741a651d1805e297451b80230a3246de22d8ef39de622f274dc7190d9200448db8e9b04c945e63648011012e04948dc514d824a0df206ec3e501ba0d3289cc69f1a39449e0e280208bb7161c2ed506b843e334c4128c289f43115437687009de728bc0118321063e226a65ac2fd085502762098411013931fe0838cb493af00bc52e85610af22934230906a8bb71a5c2f2405d915215a2018c0130022003c4fe802f14ba449c52886c9002600440078ef313d2275c4ff8891107620e431386230c1a278c5268a5501c211842bf85b31342269c6168bf1194631fc010805d148200c44e486eb091e176c6848a7093af004400780131de627a48938a51227229c44eb8895229a00824ebd12714a244e4538802f14ba004c008800f13ae27dc3118fa11081275e8938a51227229c4008800f00263bcc4f483dd005e297451b8a2f0046118441d91790c4e183441389e314aa03842d989a1134e26ac71d88dd1312252450a918f1a9a2edc21086690cd6019c4eb899f090e15a425c514d805e29740098011001e07143c28bb714c228547ecc0311fb144e6008800f00263bcc4f483dd005e2974445914d14920c748bc88412272008454f8bb7148228540188e35139235548e8514d8d92105443d837510fa0bdc8a65127a3ae477c008800f00263bcc4f485a5005e2974857861913fe449c41e4d17820e345a8efc6191075477660489fea3b718648ecc88b1075475e008800f002627f28eac40b1795474e34b886c910b221443e51d18ec627da779c6c91de500c6016803121931d3486451cf8afe179a8e6c653239715743bc51c98fca1afc44041b9836e06e443651c78fbe1cea8cbc2eb062944fe13282f7232d429e440880710f93e8e08f860f0225393e0f886e6805f429c017407385ea0992017c011001e004c534802f13d227fc0398a71227e00847278fa30eb21cfc4dd914b139101ce5348033006201cc53287510e2501ce0398401238d01ce53487ef00e546f618483dd1cf500be364802f006242fe1c1836080e7393c39f90bf0d92003c416807306ea0df41c4883110fa17cc777407380260044039826501360bdc1778881237a1e028e3c00f0022004c4ff8fa30fde29a4364807100de00bc018841507fa29241b189e9176a286c4599039148242fe1c38759217d4716184842b2387) (ReplayFast.packedGroup 6 0x1b9434980ad0152022c0478ae70d8e25941e2879f15a611843cc8adb1b72495c37e87050dd649541098ad7156e1d3414752578afe023404589cb13a6237464385e50b66041c0708abb07da107c6535255878a0234045808f104a49548839010a4ab0f141f68abf080e0c24909886c9b7336ec37e8825220e36e26ddc57f13a6321c6dd85b2a4a7178c42c42798e761ccc13c876ea4a3240c0f3524f854a26d2926c36101823942925c2b3085549263c187f110c2491e1e2842aa48b0df413c8376a4871e646b5524183c610b291fc17b078148f6046808b011e19843558acea45b1e14916523b8cc2211a91cc57f1c2548de8e0842ca46b22444458ae3038a2b9a919c17b0cb148c66e4886aa45f1184916c6fd24572fc4914ca17108d34ae30c86231a562b1c561857f091e11842f086fd19ca26ba913c60d0b7134ae56586b11a553c962c38f2523a50c9e6398c3c801b003419352258b2a3faa911c4ad0e6548862278d01108d3b2e05780ab1d95487e07c85d0a43b139487f84e6a4371e8423787790ab6113290cc75f242f0e1c41c521587da0cac1dd521394524846459842aa41f0de40398376a41b007407f520b854a1dfa901c36106ba06a4901520986560d74903c3e907d601ea902c32d06c20d743888713035214b4901c2cd00f527b621389eca403105c8ffc7e7110147f61e0864f0efd47ee3a68c76a26f211c425878b07ae22f22c4cc2d11ba42142f085e90f8a208c2c4858b226d421661688dd210947e61c6838f00a147de37c8792a3eb164430385cc8b1f14bc0d6807a8b1b16342c751f3833605fa8f8c96d0c6e31344368541037a02d40c382e3118623345d788f711423f240b2832312dd47be8f7868b1cae0e5c1f7885a9e3718f431b81bd03163c6a8f7c85d10b20fc41cb51ed97760fd442e51eb9c6a250c8708700a3d315e430b86dea3cf1d248f2c2590e69478e3c78d70a3c321ac66a81b905ae2eba8ebc02b00521c128e8c6f921c146de07980fb02fd3bbe0668eeea35f2acc00b8019002a278a8cec82b06ea0de40eb8126a22b139c88a84e28203031c0804d9180d601a46c8518388c22f228bfc36122f7031c7285179910e3622615c3071795003e0078c2aa21b003c886510f801e443a888c00f222142ee00790baa05f003c8174c69801e31a2890c00f22413ae60078eb899c7003c6714ccb801e332a2eec00f0bb93c760078f1c9ccf003c7334fcf801e3f3a648c00f19213ede0078fb69f27003c7c94f0d801e3c327aac00f1ea93c160078f049e23003c7884093801e024a781c00f1e05024600780908083003c0204a97801e2a5a04ac00f0129010e00780429df7003c77d4045801e0112549c00f152539660078e589a3f003c68f4e57801e395a739c00f1ce53aee0078eba9ca3003c7284d3f801e34fa1cbc00f072d2f660078bd8983f003c60f4bdd801e2f7203dc00f00f52f4e0078bd29777003c5dd4bd7801e2f5a6c4c0af015636228b1c1ad03420efa7b7cf6f0c3227f2894c52d08f93dbe0079163136a2eec4158f6f0ba206a4894885ca2e31a5c4344f6f801e458c4da8f6ea2c71a148b15007801e20ac803516390b244a644889fca237147c28250d1857e458a857c2c50629401e3038efa9fb3067c0be4faf857e1dfa79ac6851ad53a6e15e82a698eb003c63a4e47834205fa669c53921a1299653289fc98eb1ee43dd8a93139129a61af8363071a08fa532c00f0f4e26d45dd83f51122395c42e4a618d42102c4384a5d910e21624bac46308b625d22a1c5e70a861792528c2491f5e1c8a526c21d042e2f0a522c00f0086010418d831d13a226e2520c75d1de528f63118f34946f038452a48f3824a0dda018c3870ebe2102011c8271b99004e3af8c36802323cc618400f801e004c008803100463a6c51e49d78fc6456a011c03100260044007802318e901c64cd8049235e3e22016c79107be2122011c00f002600440118a01025200b44ff90af14d101be0e88126805f07440bf402d867601bc5308031005a00bc50a8bb4805f00c40378a61067600b40098011001e27f40178a5d002600440078fd8805b00bc52e87830f0a29943e6802d00671d24661402d8f9a01c400983931c8e1d1468c873504c60c4c40d85791cb9008e070802f14ba0cec094806f14c200c4019802d0026004400780230e3e25144fa8ca3148a26ec1c98a4d14aa27dc311874b09ce15842bc911b0041008e070802f14ba28dc0118a41043e275c4d389ab17e225241a4834d104a0f6c528802f0e0229724ebc06f14c203845208031067604a41338393149a275c2d94a5588c2320c8354a4d805e297410f80130022003c413857f0692280c4a2900717e2334c52649d7805e29745208031067604a4133839300260044007846113ee188c070802f14ba290410f806f14c200c419d812904ce0e4c009800f002211844fb874b14aa27c448f8033005a139c2b089d7223700bc52e821f00de298418487fd04de33163dc8cc4a00f1d2c019802d094618442714fc791223bce311883694ab00bc52e8a37004631e46758349069a209c1ed85b314a3118c8db4a41948229160098011001e2914018406f8062004c008800f00de29161c389fc945f221c43e471f87b208841a6409d895e1802037c719006200bc52e8a37145e004c0088023001e))) (q (q (ReplayFast.packedGroup 6 0x2b1c56f86190dc22194045808f18561b1c617c5931bbd30ae0348ac715a716446ef4acba46a2b4a555c5870d2e3542036c08f00da164c2cb85950a0a30644da46f788e22aaa321c7ed0ef516e600d817c88bb01a456385b90c322b7a0e0c86d038217921a8c3e1015319ac425406b8cd211742d7406995be190c573806b0b4a02bc05580a90116023c1a886270dc201a41c7815501d61bdc2008407157e376c19483750d8e20b4326859f0786082c4da46f7815601ac31380a90b4a190c5738351015e1b843498069071e054c083886d1446273437b8faa80d30e2405580a900d205540a980c102052b0e1c4883c8def376c03546438c861bda55dc30118552ace3c683070ff128d61bb8f2706f51bde03585b90c4e2b7a04fc637108e13a4046c7830ef101ae56f809f15ce01ac2dc8acb0afe2acc1a78ae3015e02ac046808b011e0d4431186e51b122b0c349923d159e1bdc4d78d510bca2b5c0838a35142a38ec2d78d5908c22aec569838314e71cfc41c4a359a9a329455d8abf082a329a37bc57f18f232542d885af234a211c227846108ba114c1e2878305722b4c6b2870f0e7e20d456b8d99091e1bcc18d8dae815b1bdc233409f80d616e405780ad015630bc56d8c9f0dca1a4c6c988690f72207c56f8acb156629cc04f8a350c461d443af874515862b4c55b8ad714e2123c2c489829b272b2c05780ab00d6327c3728693185e2b6c2dc857f144627342f0848515be188c5618d5115ae1d1468c4c9f86a22b7a617cadf069e2b8c565806b0b7202bc05583510c461b94559857f15861a4c7008ad70bb22194047808b0d8e0d442d2808d185e40440708d85156e0c240248a551bfa2b4c39f8c9e985f1a4c43285d9011a022c6178abf083e101c4368a231b1b27346c685e4985f023c04586c700d20cac41685a10b3e364c07f89b5217e081461f426b8b3e20b2035cadf112a222c573808b011a023c1a78ae304d61984567865d159615fc5598c2f15ae361455b8db9202203841018abf066237f41a78ae311162b9c44a808f011a022c8088203157e0f74034806b07fe2b6c55b8309015e02ac3c1878515a61cfc7088711106628348fe86e09bfb0f745da8a151c76250c87785b3069a2b4c22782131ee536e656f889515b630bc56b8d85156e0c241a78ae31566222c573808b011a023c1358661159e197456585d90b4a0ca41c18db91c222b4c3c28849143622cc215882d080237f2708c34f15c6169439f883d0c462b0c0248c9f1cf621243dc8a150e6a346c7944c9f8f06327c3888a231b87084c68d8274985f0d3c5718adf11162b9c44a8adb01160234047826b0cc22b3c56585d90b4a1c643dd81c50fda2b4c6178ab70612370c1c18e111cf636e61e28db89c230ca403580690f061dec6dc882d07fa0ea46fecd9306ed370e55b8adb15ce0234045808f2022080c8de8abf0f060cc4416877b0b42167c9274c2f95962acc1a78ae3015a02a4046808b011e0e1c3ac8ee9051e0a343118213047209145619011091e03841ee8727185e0d326dac0e1069932a608586a10bc92fd646e8c7319512fb62d08bf4974f08cc1b1426b84d62b6c44a8ade84d737f41358ac3174e2b7c3ab874b15a648d456b4ba7959615fc05780a915be0d443118ecb09ce1394227848517d909ae045808d011e09ac5678acb0afe2acc1a78ae30b4a12d471b8adf15a60d445d39255193e211c50a8e3b1a3616bc6ac844f157638843894c9f80da1e0c387847b0b3e140c3298dc3193d2e9e1a8882f0e7e3b2c708426b9bfa02ac316826b015e2b2c2ec808f0116219436386e1069e2b8c2bf8ba715a62b7c3118895158638dc56d4ba7869e2b8c5598acb24a62aec055862d04d602bc2ec808f0116219436386e10d2e2b7c565857f0bb20d3c571808f0c4620bc44a8ac315b6380456b925510d21ee41948f43105a11242564acb95660d3c57180af01560234045808f159636d456f860d244e1b8444588950d261a9c5738adb159e19842c08ba715a616043309253157634943ab873f0eb22b0c56b8ab70f7621a45118a251c76351c4fa91a30b5e41e4182845d08a6359292aca23144238ec64a92210b5d34062278d00a4a719840708d4d22f7342c8d14ba7869e2b8c913889515b648d456b8ba71c6e2b0a8bcc66120d13e0e415859d01fe0d8a710c21304722adc6dfc3091e1d36ee29c85470fed0d3e1a7889115bd36e6034832906be20b42d080fe9b23140c329434f869e2b7a695c7431745178e1848432869f494c3c180af0156178c37286930b72183430c86230c4e2acc6dc917910ba36441a78ad70f3e34ac569434f878a2b0c6df8dbb15a61cfc1a788389b772b1c565857f0f061bd423086fd13a636ec6438d85065216cc41680d51b2e29ea6dfcac7159615fc5618783011a022c047901101c236fc8c18ad29b7f2b1c047808d01164044565873f1b7e1c4c60e844f088a38848834dbf8e7e1c346c28dbe9b232b0c56587831b223e0a6dfcf611b7e366e6cb882c869f0d541a78713183a11144164d91958e15fc55986f508c21bac56b8d9b0fbe45ec4e589d31b76237464388390bc216cc3a6848501aa1cec6c8832904c229ea8bdc7050426361455b8ef515760e0c1948d7922f620b26dcc5b90c322b1c3068acb0c4e2acc3118ac324a61e0c05780ab0bc6) (ReplayFast.packedGroup 6 0x3c2a98dc82b06c64c5c2e08c6910c1204e40986e2a633104400b5317905603ec1b153158e2a11e42df931390c24c461f883ef00f53c2e03d8c691e154c3e22785d6a3df224c8f7530d854a0842925c6971c25467e15c924a856b0ad48cf530b977621822c7c7d10fa60052034c0690b1d47e603491f8a40701a4901520980d248228f7c06923dd48160349204801f01a4007510d80d24432887c069221d44460349110a17701a485d502f80d240ba634c06918d1448603491209d7301a475c4ce380d2338a665c0691995177603485dc9e3b01a478e4e6780d2399a7e7c0691f9d37ce0348df29f6f01a47db4f0d80d23c327aac0691ea93c160348f049e2301a47884f0380d23c0a00bc069002d00560348014803301a400c4f1580d23c5272cc0691cb1347e0348d1e9cb701a472d4e5780d2395a739c0691ce53aee0348eba9a7f01a469f439780d20e5a5ecc06917b1306e0348c1a983f01a460f405180d20142029c06900a5304e0348c1280f701a403d4bd380d22f4a5ddc06917752f5e0348bd69c8f0f041dd81d31c8d4c265be91d317391cde0348f93002a006400b80450e6d19e6034867d0cf201ea983c0f9034a069c88e882b0ba14be61c080f925f14ba62c88331114e1ac43018123024a22042fc855b24da4ba417983c3260b067c0bf5303870a3d6a7ffc06900323ffa50ec89d143a22fa980c87b245e0df297fc069047243c4389852d24054bf637186e70a4e15ea97dc89519b9481e0349206a5f344741b092f785924bd60d683fca5e70b341658364a5e301a45dd877aa00301a400c9000a4bb01a41bc873924ba1cd273bce770fed4bbe2ab92ed8b32196c5f2865325d7068493952e9882e0eec17988809d7b076c75e52e78ba2175430b847ca5cb01a4341868700f54b8e4388dc9156d4b8633c865894cb01a400a801914c94b7e3bf877905e60a9a96dc06910b64b6c8f652dd80d2005c00a801913714b5e03491ed25ae4b6e1f98e56a5b30bc415352d780d247b43458eb8a5ab01a433f868122223ae28f6c06923da2162969c06908ee3fcc38787131d4a14bc165807aa5a3154c2238504a59f01a427d807b0cee05b432a52cd8e9a1cd2965c12306f94b261168f08a58f025c04d84ad258b007409352c38fd62202939c1d124e54b0632d92bf876e1dfa95ec13b2577068c0f852b985f20bc43bd52af83b64aba95bc7410e694ad60b983c0a5670a743bd52b1893e17e2957c1d30ca94ab620e841b20214aae1ef830708554aa64878226a54f1f6c43c52a58d5e1acc80852a3942a38ec6c352a183ae034a55fc7830ac2205a141cabf00d20a0c028489f864a227a94fc3911d914a762bf8e36822b0454048529b8af61b7a94cc1c516514a5e15d8312a52b02ec0b24c7b809231ea949c8571932457a948c25505154a3e30685f8a51b098c39a528b8ab233da944c20105294a1e8af928599323bda941cc9522bd27ae639896710da21a431b82e30a8227aa940c5010a0612b293fc46124fb123c6de527b8afe352293cd12b108d49de59c821f160949d659e8785167149ce064817ca4e301a443e925d10f149be5948b1f164e355458e526d80d20054817526b8dd61bf2934c58304322f12933c25706e949960d483fea4c729646779038a24b106c89252618d8626f292fc069002e006400a89fea4bb075c60950f596d22db487a8b0aa45f0bdc7c9521b824a17ea7c9c0691f250b7613382dca1b3160486c4f838b223e0a6a2c3351a89479e034819d00f539be0538e6e821f038408751738dd648ba526c029149925d60148974a22700f488950d9863a4362101c33b04053d8e01d8f6289e313c490d50dd863a45ca868c33121b93dae52f8f6a9b4b1eac6d24c918b223242780c55d1e0142ae3ec91e699a7029c669505d8c0642aa5e8c33117a10ab6156905c9f830bbc7e0408b8aa6022a107c20f21a13a6e1038e9a89c7138c2a684e6a4b701a400b801500322722525ca4b24b101be064806ea4b301a400a8019002e2a4a92bcb1504b62e3267bc06919ed3e4e00b8f92a4a708f438a524f91de26aa91ec38920b148d6109844f0e2d489e3788bc2a3fb0dd4877c40110d526de4db85e6a17f10042155083803608cc7284fab866e20b27b9c59110593c9e63c8d869db70d141a6832101cd3b2e2f688369c430cc420a83749c230ca408f838106f137f600d80fc9bb70ca4728924d0036483a6dcca0d0ef536661e98a9a9b2b03e46c9c38b06c136261e988489b0b18846b2c391107933ce19c882c92ab081c11f43e792aa0f9a64fccf309bd31be06a836498570a943bd4be58b3231ba573c3dd21de4502571c25306e90b56216843305aa0c2a56fc01b040a39424f6c6ef03ea1bfa3e5c9ed0f952b6e5f2824c85bf1f1c43582df156d2b5e00e80fc959737944354ac78c42420a55fd11721fe139255bc6eb0e4526d61c4812688bb0ca4869434f840a08fa057c3311c5102ae3c488bc811f3b6c6c7408b888e12ba036c78317f901a656f806d157e11744458ae7080e02ac64f80af00d22b1c30c86e10d26225456d834f15c60f344368a291166022c7a58ab68117117444a8adb00d22b1c30c8d85070e2b5c7748aca80db377c0348ac708ba022c573808f10ea01b2047c069158e164c2cb8595136a365441585de811702ac64f80af00d2)) (q (ReplayFast.packedGroup 6 0x3b841dacd41076a248a9facee127b20fec9fa9233287a51043bc88770aba006423f809513fa1d743a587eca8830be45d48092a87b4afc32b4ee1a87a4fcc95c8ee1083d50ce00a89fc9dc350f49f9943327b211dc23c86ab0b264ae46a08ee102fa01d40cd92d90ef6510420f4dc18ea23702a20c6530a0221d43e7857b0dc950fe464878b117950f6a1992b927b250f40ed8f01003250c43ab81db002a00644fe541b8b32506aa1ed43325724f646c894310eae50ec4fe8ee18b423b8400a543b83a602442d08654a86350b4a18847aa8674ae49ec943327e6107c9ec943327e61aaca1cc5930ca6195483a9409286f13542e85435967e2e6c5958ef7063a416c5115401970a2e6c5cc9401171950ce1fd93f527ee50cca068f010ca550ce1fd8019090250c603c92dea85f00542aa92338b4248ca9fdcb3f17364fec58a542d8a3e110c23d542b96761eec59e542996822e7458b82dd1659509e59f8b2b063a0e7aa12cb3504062c82a11cb6d27be17aaa10c329249a0de24b1c963097d405e18e9016a4ef49dc58d541f8c065062a0ec5930cae50242e8541b8d72006400a8efaa83317ec6b3926d024612940225417870e20eaa0ac6cd0d9e2072a09c441095950460648126916b0f7445a540f8082483aa06c59f0b420252a05c19f24e5502606193eea80f285c8af54058b3e168404954039756457aa00c1c517254ffe269852509054fe603b807907f94f7611782cea7b34f749ec93f32572005a9f9c1db03a635029ecd3dd003e4f649fc870b27e64ffc00b817903b6195c27d82a508f61dec3a087530fd94ffe19b82f527fb0a7c10853f3882e106400b53d9a7ba4fcc26984d525724f6400b53fb85ba2caa9fcd3dd07f64fd400b93f785f21de29f9c01f08fe11ec38580770a3e4fcc9fac1db03a6195a9f9c01b002e33dc0be82f10cb220ac10853f1883a106c00b53dda7ba164c280877926fa194a9f7c19d02f9472e2aa91ca9ae72dcc5c88d7316a9109618e8424a7bb14049ee53ed86ba0d8c1c092baa7d705440a981a302054f965af857f16d94f769ee809901364f9420f53e9966a15fc59953e789aa13242fc53e5a7ba026400f801b0d7e4f8c0be807708f6132426987e50abd4f8e35f8656a64f0e3499353e1871a0d729efcb8b091e2d3a9eec50124154f6e1f8807aa7b31ab40e686e0a7af149423d53d58656406a893d12713894ad690392b4a7a7075c0e883c2a7a32e3c3308b76a79f123c2bf84b9189224f29e6c1551dd201529e5c339078536462cf8d90a703005c9c053c98a4a14ac374526998522f842db92690b5d1ec61f987b110b546a619591a8a78f19ec7cf53c58fa21f4c93653c3903a205c17382bb0eaa0c4a948c22b2521349e2bc8d26a78320b4196832f00894efe197832d2739255e11a8364881f255c207409f992a25b404f53bd8e861cd279dc15d1e754eee08b8392a773019c4f38794a76f0cd41998f6ea76b06dc81153b3883a1adc44053b18e824b4a9d7c11b07254e6e36286c3275e098c9cd8333273a1cea9cdc26306fa4e6c2fb8f06a75f0cd400a826325954eb61b9873aa7570f4c6c48c45073d4ea61998090a563181495853a78836107400c40fd8ba63a9407e53a584ae0dea0a0c5d5028217329d1c6cf27452e8e3a7849d17454e861c293a0a7471b2c2e65363a5ca17449b180fca743107408d837aa73f140c3bc539d895201129a9c12526a54e6e8a6837d25964d4c9c68040a29b10748a653999e2a1cd29cbc3dd08594e561c2805502994e4e2558e5b0822104c92c5391a45e1ce29c7c73b0fae1f6400b538d89521cea9c5c6e90d5e15ea9c4c57b0dd14e1e80f837ca70b049478a538385d620729c0c015003227ea9bfc1d91e294df62ae81db05f2005a181c2b5060609d27e8c1e51fa14dee091859d0c014de61bc873b1e2b1f8c3f0926c903f207c40b82c70625243e48788c08e631b14092841d012e39ac3988f150c02167404853778a064b7a908d21114354dd6194837f1cd94dce1848e7aa6e312a4255801500894dbe0d281f0a6db006400a801714054dae1318fb70c010c56146828b05860c529b4c32906fe499a9b3c07b08f217329b1c07703464d8a9b2c3fd00ee06940d693638af61b829b0ce5101fe4d7e03a823ea6bb1cd41318a4a9cbb0c4c72e535b8c364d6697285d0a6af08cc1b0535584c6106c1ba53538fd21fac9364f159e2a166c3005351893e17fa967c6ad259d4d3e187881aa69b0cbc19689faa69715fc6d74e499c9221ec3ed926ca693096c1bc53478cc218ea80cd0190ca947862c98d412033194c0b984fb00f50ace1ee895f142a288c8c8842d176a353415991e1032240628c9c3dd12be28542168d4d03be464a9a2c78114263f029a1c59f0b422722677c42b19de0d129a0c389070e014299fc6071acd3ade1f78eb69d67221c759533d8ec6187499dc38710794ce61bf8329240534fe8ce825300851ebe69f87af266f216c42c868d22214cd61d283a106460c941eb83d517854cce1168712a6631e8439f8f430e6a4b44997c20b0f014cb639f870ea6570e74148877ea653147c3bf532784560d72992c85d10b21ebe3d791109e8b1cd47a28738a64708cc38a53218cce2f2a98fc2a1002d3cd63cc8f34a63b1cec39a874109594c6e13082530ed93c2e98d83f307ea) (ReplayFast.packedGroup 6 0x25c360947b1d3e525c2be882b0b26168444080910f7207cca5a84d509a61d6c23a86e1062e52f40ef81eb03da084403d824505520b3c1e28b9914ce2a9456e8b15171a2d845c98afd061239ec219878b12be257471d8d47192a16cc391835101b2489a804c3a320120e7a2f1cb0b0bc62db2a5ac3a7285a52d43bf54bd8eee0a6c32b816d00f53fc628d8ff0a92f033ca47d3a9105951ee360947a819f0e9ca4786ab0b262ee46a0882d1102033c3f38ffe943b28745d7548fa1e61c2c1d386ab291e20ac2d08881292e52f432b8557245e49b41be54bd82fa01dc0cd847b09aa134c370548f8d56194c32a942d09aa134c370819b291d52ee415825d06f9525e4158f09280950d603a817101260a9a970d42d286252c400b50f3a5c2510c87985930b42120423f93ff07f601dc26a9497286952664878222a8eb0c245875435a1e6164c240807900ee0fec2d092e128861de43bf94b325bd449e92c8f07152543ce9709443224e409483a84d509a61ab48798654a24f4b84a21912728ea218442c9439078a1b3c3498fb501aa51fc27d9111286951d6970944328ea0e9c24083fb293201dc32986590ece38ac35486a7205d52e60608040a5c34b842c985a11a5e120423f93ff07f601dc03c84d50ef21dfc96f94b7a966525e3569496a96b521432b54b382fa4c7c2ae8656a5c321dc97086ad28ca195426a84d321e54b86a3a912725c25002a40d4b109f652243bd8297290152c63bc82f30efd4b8689394b10d5251d443b949925c21dbc26a84732966005400b92dd2702080c6d989e8a9671f8ca44877b052e52042e854b190ee194ca1c83faa24f21dc35594650ca6195426a84d307f61b840e49438a0cb005489345c7971241942e35127a4be496c00b9127270152be3f38f16a95b094410854aba912024aa54cb7116c62cb46558afea94f08a410854a5812e1fb4a3c54a3812e1fb2a50c7e7293f0a5c3bd549d82ee02429eccb8517322e349ec8b92a7530cd49d4549b9802501a970c74f1daa526483a847d28ca1de497080770fc60754a1d54999daa34bc24083fb00f21dfc812931f25bd525e32b86e1292b07240be502fa05e504612b837506fa0e14a085493846a0d72a48c8970dca07240f8548f9c5620b2a3ad4750b2634bc240847f07f601e43bc877f1de24b7c3e8931f0d5a51b2a46c3d30745522e2fe80c11df5522698f877aa90f0a6c3bf547982da05dca3c807aa90b07440bb837d041602429ddc37d06ea4eec02054839b92215aa40c07b054e03c4049547f8ca651bc32c547da0ea1dac3e68778a8f70e9c85354799f3a0242a3bd40906c551d64168333066a27f2a39c82b06fa0dd41c08eeea8e30ddc1ba804104ba49b2a37c1d5281140be00a902f1f260df2a36c4d509a61b7aa35c6570dc20724a0e54698c06044aa33c4071671519683a847d0a56194aa31c4071681518610f8b2ca88719ec697543b802a05f243bc6711a5d0e9e43b83a70886167c3bf92b917520edc32d81db28854e0e14e877e8b8f2e245cb85c717393b464168339066e3bea1d3c877185e0e9a4d6c6bf0fca3b421dac7cf0ef50e9e1da88771a5e34d43a08753074e26b2960d2b9053a3c063bd877f1dbf14043f649ad935a168432292b924161de404a87ec935b4ae4a2c89ad0a024b025f3c3b70cb526b695c8be68767075c93643a7876a34bc69a87530eb61c2c43b852b082e0c5c33b807b053a0e9c4d6877e874f0ecc1d382ce90ef0ed429593830e164ae443b8f0128c2414c2e586790b261d643a892b9287636cc4168edf1f723b8419a89b904064042780c01f1b823c040ed8018a8c321dc9c192b9076a14aca3085930c8a34d43bc877f0e821d4c3f6940d05365152a30c3b50ce20ed443b93831a6a1d6c3a98db327f5517ea128b72a8b319043bc855d0fd921de9c192b90e160ed4295865d10ee3704a2c87510eb2414c2c9867b105a100420e8db31dc20ccc19a92dd24be0f344f48021137640e48e0884a90ef190443b8778a8b30ed42958dc10cee01eca2c85a10c8a1dfc14d89fca8bb35345955459a5725162a2dc5931b6537062cf8dc0a8b310744168ee1066a3ffa6e0c01d0a063702a2bcb2f1a962c02a2ac67700f5514e5b1857f16e15146196832f1df5513e5998b6504062c7aa26c36306ba0e0407f544b835606b41b1544986fe35e2a23ce2b0cb551161c08d78a887157400c5383876a4e0c32093f703b619c4697801f1e020062a20d2b9083d3b7e14d8edf002d50ee6ea93f583ae074c048833501a54e0e1da867127054fce1e98d4d188a0e729ecc6eb24594e0e1fd8d2f003a167c6e05329994a2ce282ac2f927053b8619983350129370632d81a103a605f21dad3d91dc2415495c8dc108e2164c9f99329076a50bc04a94330ea21cfc5f3c7ed17cd4ca62c983b510ee2f9e5f3877aa57f3abc1f783f107524ca403d4dc1a0aa4ae477093d927ea076ca178dc10eae11ac4fe4dc1a7ea076c82a92b9257e4f64a1687790aba00646e09432a7eb415495c870b1dc24f646c88bed287a50ec04a84fb20a63ffa95fc4151dc1415677093f50b264afc43083ef07e20eac82a807aa57f510c9fa93f31dc2510495c942f27b24afc23489c5012a27ec4ff94450eba1d2c01081c524b5511604a8ffea57f164c83a92bf0cb1510e3559441a7ea))))) (q (q (q (ReplayFast.packedGroup 6 0x43dc19c9500a9ab53b431f94df0a5650b4a7f51638e1653b431f94df0a56458c3ab9053285a53f28b1c63f29be14ac1d394d500f605cc0d69163077a20ac19b83390cb6140c28082a32a0302447ff54d5aa02537c1d3950308d65352a81d4ed285a4e0aa80d4ed29be14ac3a9942d0c7e53fe23d94fd8b3e196c0d094fba70601eaa76c67129bd53a60be80991a5d53569c1829d0c92140414c90f729da0efaa57c045008217faa21c73f0e96120aa17c7510eba120a8b0cb13172a2e0c59e94d5165118fea1786c10d7e537c320852b22c218fca7484808c7f537c295863f285e458436086bf0c821c2ca749052a2c350bca6f86790d821afc320938322c252bc00c542fa886537c320942f10ed510e31f873f29f6537c3209442a9f7537c31f87510a561d7433884828c7f18fca6f8641285f52c4a7b4299866e0a641e1463fa9be0e9c067942f29ca18fc41654f98c32204aa7bc6a90d5a0062a3bc9431a953f667ec94769027204c37054f596c215fc5b754dfa9be110c8e654f3963e087c58454f184ae0beaa77c57f1aa147362cf9025239a53a6a588018a85f482c32785de9d2b0cdc74a43b18762193c2ef91cd29da0f0c14e82a300f606a44fe94e9285d53b619c83ad0c87024c32154eb9a5e193ca7283bc87630ec432c45df866e177aa74c1d901a5094612882faa9cf094c1ba8281042151f63a3947ca9bf537c6ef80cea9cb0ce44fe54e38ab2157439d54e185320842a30d461162d537e2d0882b074e537c021804106f9537e06783a7241620ac32885dea8fb1d24a3e53fd802e09749fe54dd82f21ab432b53fda7fa005aa6dd20b012a34baa21c6a91a5f1de4a5887ec87630ec43bf40cf819e34d4697944323bd1b363668126a9b3164ca6bd47f0ba152de0498095012241927dcc1c5167134be0678d2f0b2634d443b86191f6a3ee43a594a4a967098c1ba4fb9819e34bc30c8fb51a6a21dc2c98fb90eba52927dcc0cf1a5e18647da8d3510ee164c7dc94a5a0ea51fa7dcd161019e1d8ca528fb91a5d1b2658c86c9165d52960678d2f0c323ed407985931a6a21dc2399161294a525c775809320c934be0678d3508fe1d2c3ae84d5090201e403b83fb27fe34bc8b08de90ef24b7c3bf85a1296d34d6a598d35019e1d643a891611f73164c7dc541d8af602642a7941c9bd352c48e68de8a967516c69ac0cf0eae1cfc3a891611a6a52caa6ac21f0021534e5c08b1114b22c9aa68cbab0df9533e5848b1f0d931e1436454cd861237b28b0c0cf074e0c5a879c36306ba0e3c07f431791164582067c0cf0cea033c87983170e82533218bc0cf21e60c5c3a994cd8ce234d2942d28519490c5e18b80cf171a2e6c5c987bb17322cfc32e94b4a9932cfca5acca51932215aa40c7bb10ad513642583cd1a9a2c6aa23c3cd07ba2c6a18bc0cf21e61c2c1d386711a6a1d6c3a98316a7771974951d2a319491dde08d926c862f14ac33b807b290219c433b86ab29420c5c167829b227e513444093bb0eee20ac9d49446a89b0ca46d985a128995206295867700f60afc1fc877f0c8a36ca54bcf4d10ad05162cc86a70ca5033ea5a90f3019e05144309481074e2a5c2c993b7a76e20b2a5ad0f3019e051442c886129020f14a6482670eaa52cc2c98479239a444425794b5154a2cfc5a88b8d17362e4c5958b6f0f760c74203848f10ae288c5108943139a351c4a6898b284e0e7441181570caa1a4c36785eb20c202e406a834b05562262a65c7b910ad532642c88612902224c3b654818eb611d43a9911127f504fe1ba813f06f950d630d921ea8673e4c936837aa863156425753c3a5761b8a7decb3d04062ca2064c0c900810a4e2cc82929e1b101c59d46cd83b2074432b42979f7a2d920a2d0f32862051438594c90b264734a65877b29120a5c6a086cd0ba25204a1946cd8d9e1b349e14297a86a3c3414b943aa9971f4c2c78ffea99350c42c9948ea7874f0c3bd54c38d5a3504a3c81c92923201c40486e4a86343cc0a28753285a11eca1887790efe3bc429287d1263e5216356865703921b92a36c0f70ba14b8607b935aa39b14048e64a979daa50b4a1892e10efe0ccc735948503b2195a186c36b105905160678897298643cc1d3830d0e863b54a36859308f236cc416857b27520ccc19a8a97028a186c1c9546d9daa11eca1892e10a4a39ac35681cb0dc90c360678897298651b4879870b074e1db4a59859308f2525ca52857b028a172430d94910da20c3400b9432861b52c432781af00f60a5c18682cea98f4b7477b9380a923225c6a086e5033652420a2c5d10dd24aec0a280ed02760dec98d8042a98b0ca41bf835ca98751b406790f30e161354269875b112e1ba436f86ad27f64fb619493eca9830f4480154b58d4e180ca5a54b3a85a11eca1887790efe52c403b801b296602643f64e2b833e38aaa5fc6a7296b166432a940b0bfd3ee67dc882ca94b525c35694a50ca93ee67dc8333066a26e410189e8a92f14043548652a8db43cc9fc83f928da1d046d9859308f551b61fc93f9019e225c879870b28da11ec3b6859328921724a3f81a901f214042bd90dea8db0fe438583a709aa134ca3686e90d5a1aa40d283fd21be0afca2283810ef604ec917837aa8f70e740de8166a44f20ac1be8f932976010a067ca5d21e61c2c1d3844f019e) (q (ReplayFast.packedGroup 6 0x22fc4988baf037e0e84944839e9fff2cfc1e686930dd62b745528a670c5a212ca5a8a15141e151c3e38e352a3e3b3c5b786a10afe2ebc4998971064a0c8c277889d2226116c47e4649a40e54d4195864917da3644a1e89fd0a020a948ad83c102f23ffa324cef1053a2f1c8e583c113fa192490551e18cf247829eec29b27b9510e2819442a86f19e42c9945501f650daa9bd45500f554d619592072a2d51e61929112a7df028c05284308f5335046c887a922fa51e49f755118b26185c3388c8d23d2204ca4b8d91101a201c0cd81c9019e54440f894890b9e03b402245758aea4f12800c015200154ce29b8720a7b7545c75b93daaa6344444305517877a0eec0b9952aa78b1e6c06795289d9f15e43058113024a4f14767879d101a545a767c5991d9e17ec24f849b02465224a57552f84921f1c55b552d8a361bf2a95c29d00f554a63cd84fb0ce614c2a93c03d00761c92a92cbd92031490e33a9242aa471024435552189f614c2054c3e5015113562c9861709a9367e2278d9f0531255615e8954a3ab0d448ea551f88c61e3c37e551d8392066c0f8551b8ce247a2a8bcef10dbd54462c98c8d0af2185c33891e9102620340e4819b019e07c426f81430b9d3f3e091849b00892ff65ca929316790ec61d88b9a8f5303cc8be444d9f9e54421d8cbfd29921ea41d8879f089a1c545c68b93167e1eeca8b875b045a08dc5a889fd25be2f642d084fb1d5e01ec0d4819f10ae45f432a8a2316c21a4c35389cd29de2dbaa8bcb15167e2e4c3cf8db910ae101c7e78a2921222caaa88c23b17b23aba7e7c2c90f3e08cc88884fb25bd36e633a886087632ff43cf83b08f532ff4a6487a9076236e438a823b04662f6496f8eaf09f644426dccbfd29921ea438a8db910b23f3c1648bd89ad71ea433a8d6a97fb2ff45cd51818cd619a445e4bfda992545c5fe83292a212ff65c68bfd17261eec8c08b3f17325324595885700da2882a8cc65b03424482a8bd181167e2e645fe8b93162a545c51488b3079a397aa8bcbfd23022cfc5c69481172554560849112a6e70f349b955138c3e2e7aa88c37f2a1f08e467187149dbf3b7c3bd550d822e0102a85cb950f76518c43555098e121e8490154fd8de21c825cfc593173d3c0689f94fd04ba3c02a83c601099e17ea036cceb192a36240368c30aa031e0c7184bfd97361e5c8c094c917fa1c5411d823325be140ca8089fcaa0b50146d95343a68638244e454558b2603eca2a550382e21952a80c5a11c112ff68c0879729922ff45cc54ff884e267ca764bfd96562cfc18e83d3080e2ff47185095832a42525fec94317fa30c2718c94f144638c2a7ec20b227d53ee1e9831d073953b625f84c10a2215a2a75c1e5179553263838298a3030ec43c1870929921e8489087a302e60cc48c0875b1de253941e28b8d17262e6c5cc9143162953a64248b9ca30302bca7481830f06299c5528add171a2e4c5cd8b9916a22cac5b78ba90f762ed489d8a17141e0c1c18089f518e61fdc5309139230153a60b9832b240e512ca72c3c10eea48cc32c882b0b3e0f0415289fca9bf406432b882b0eea0f02a64c79707614c6633c8d40a5db2d4c2478b709b731d544038db8a47f104c98c51cb867248fa320cd2304762f621d8c0cf25da53241d8444d8b3e11321d8c64123960ec4a6ad2b903b64f62a64c33724160a94a3e84fb0a021dec118807b0fda05cc95c85de8c8319042cf92a38b4227f2320c44d254627f21d8d1cb1a5e140c327864b0c8213ec2ef83b129d54a8e19c817b285e2fb432d92c1257213ec280807b25460052226c503089a1de42ad8d2ea8fb482c15282110a021dec17b87ec996732cc43554558cf21752a21c49b089913de2cf86550ca605cc27b807aa85f05ec5f690f71de14ffe77884db8dca136c37152eda2b618fc3aa80cf27b24ffc195871504664bb2951c1d725454ffe31f915b27b21c540bc8a0d178e4ffc11e84130bbd4ffe164823129ca0f029ecc0151ffd4bb6416859f0b420242951c1ab01a5456e3e9915a9d534ae47544ef18ce6515269ac08b0c01027600c926d013918fe28087d10ef1135633885cc890320b438a859f046627f21d3c2c907fd033e14c80cf29be14ac3389442819f0a6431f83a71d3e033a149c59f003205e432d40cfa9be19d414c863f29be14ac1498481019e00742cf84430cb606840be81c928fa19c49ff848309aa225c3734481a9be19c414994df0a5634d2149d4df0ce20a643a0863f29be14ac32e844f285a11ec00e859f0882196c0d094fb24e605f414992a28533537c33a83a705320c5c7784299a9da0a64a6f852b0902167c00e848309aa4ffc1fd863f0cba113c32d86771de24bb40be81c90dce22349ec4ef1a9be14aca7682990902167c31f867707f6196c00e848309aa4ffc976817d013207243738ef11a5d4bb6a6f852b29da0a6469ac67700f60fec9c14ba987ba2caa14ccba9074e0c5ca6f852b0c7e53b414c8d350b3e110c5d4942f003a196c0d094e89753537c33a82991a6a110422194ed0c7e537c32e8ba925da113c951cb9924032d8459f92a316dd458e4258b9897530a6469a94df0cba2ea43dc89ad973253245cd4299874e458c18b8298899320ac32390f68533458c31f94df0a560e9ca6a84c909a611ac4d692010cee01ec9c186490532) (ReplayFast.packedGroup 6 0x268e338814520ea19c42c990da91f3029c0508ac9091e13022c7c29920ea442475d43b7978a19e4a9a8fff00f60edca2a94e5053109fe0c483b10aea1d843168a67154a2b745c68b8516a22e645b086eb1c5a09fc595858f135e2884434886d0f7223e477b8b3e91f310045b08b5129de2dbc65086a71b263b3a2c7c4610dd6339464a8c292a3e10840548219117a23044c78f7109de25bc19088a1091223fa13fcb9916c2163c59f827f074b288477b427f96c21bac59f876116a211846728c950dfa1e0c77b8a23139a53bc5b786a704fe0e922c7cb990ec22d442c789af144221a443687b9080254d43cd8ecf29de32845b7458f978a1d845a886eb1c5a11846728c951852547c37e82b70f06163c51189cd29de2dbc3538c048b1f2b745528a6710d221b43e391d487af478c411806a850b0d042d942518cd60f5c42542298f36033c142418997321a4c2ba81890b2608a459588f9167e0c742c7867926323644329815709f6140403d816d02e24f644fe87d3061e0a84128950308021e0c9d5458f87621a4c2c748f98d2647843ce8be6845306242c986930aea1d841d882290cf23644329946509f654da114c5750d26062411483b10b1f1e74a1b4229978a47820c4cb9907622e145c686eb0aea1d845a88b6108c208a40c48b2b0b1e10843c894d08b1f299c5528add167e0c74375858f142a38d471d893b23c630a42c2858304322284460866b01c6388a2c7cb3f063a0f4c23086eb109619a42c787011396275449989490b520d2a2c7cadd0152299c45e892911e20c741e984610dd62a9431688f9043226847b8893b129e40240df8fad02cd06262ba87610d26364c2ba82290d2606241d2d377019e3bc41d2418984522e64154833b167e15d43b08b5107622e145b08461171a1bac56e8aa514ce1a4c133862d04fe28545078e351c76351c63091e3185206242d7893b0cd60c8ca4c4189a27a160c0fa81f7156e219c2a39335037e062213fc2a906762cfc3b08b5116c2118456e8a6704ce268c6c8858f22be0d444fe878f118a07cc7ce89110f72088c688885684532d845cc85750ec21a4c13f82291b272034407879d1b263aea114c229180b458c06782851de201ec5f6817313fa177c1529503039a52443bd4229a2c62cac2ba876116a20ec45c28461171a1bac56e8aa514ce0aa41888229180a353450a8e351c76478c9344d698b6e16bc0718d68980b458c32e8bed180a27f47ce9503100e20240bc86e5039a43da13fc5750d262f1413f880d101e4ffc75d427f84fe15d25e2c79d178908a614e91cb045227f21d2c28500f60e94a6189fc91f3118437580a9043222f47b8898f12660c8444d848911f214fc2774fe78b261732721c3e9046a0cac1ae43d58f220f544244d939de21b7c37281ef0336390c31543a58ec208ac196950303d605b440986550b32364a0c4c8270b0a44f40fa81f7156e219c3e383a5073a230c0c48fe6aa2319e498c865309f6479c8be55038c7e527ea4f801698df084c6375377803e4ddaa61c5a12a05364e31580f51b25527e3e99488a86f164c03c8671191a3644a61940925cd08a6114829b059d163e2d08655292e05dc00a858f293d50be2818a12a7ff05cc77894df273f069437252b589f6482a13fc69304fd4a8619c942f254200528b1c5030c7e456c1494fff86564ad403d4c8b8c8a4e0a13fc0cf04fe0a162bb952884ff322c13f828524112f161f483111789322e1959207178a01ec77881731b222fb41e082a50082010c6454bc5853a08d416745758aea1e645e28b3f17320ec42ba8783170a2e343b58ebb250e060c58a86932a222e645b08b3f15ba299ca1e915f1ffe283c3348c73117e54e25e2cb990aea20343c18b1507622e145c6876b0f3a3aec3cd8bc5286e2cac8b18da8978b0ec43b58b8d170a2c549ff81731de24e7c35394e51656087c5cc943d17522f12a72c32b240e53929ffc693273f05cc77893ff034a537a2bad2430ae9458e5d58bb48aeb0ec43b58a1d0ae92f9e198859317ce54fc76787d10fa64f640bc90f726313b3e788939f13f92f9e209841127b214043e88be70ef9287606784d48aeb15d41d88b8d0ed628747674ca182f60ce4a178ca107861af415180149e230cdc7884ecf87622c545c28b2b043e2e645c6876b175250f47678bc596c22e643758add154a299c5b7857f22c61bac5e28a231a3a54f25e2c94323d62f0449d834d08b60c845e2553f867250ba50ecb15170a2d845958b990dd62b745528a6717523b3c5b7869f0d4215fc50e91638cd2547c5d59162943b50f410f86eb2a7a250c6a391eb12760d34a97845b0642038c50e553d942a0acca9dc40923a953564a182b28aeb0ec4067876b09aa15d29e2c7c5092a1c822bac3b1170a2e342ba876a8c932adc12283748aeb2d845cc86eb162a2b745528a670c5a50f42ba8649167e4a1c77b92850f1e288c510866b1a8e019c46089951d9e2dbc9e284ef0a7a1f143904ecf8d4e3b3a9e2c6eb0afe25bc19283231142116c24988fc9ebb104c20893d88c9315e49e295350c921aa4a6a45758aea2e645b08693287a2b745528a670c922cfc20383cd1ffe19ac33488bf2a72288c5108d472a5e4a247678f5caa73101c3498add154a335443587c7175e1a847678b6ea87b28245d5802ca51333944a68a09118a))) (q (q (ReplayFast.packedGroup 6 0x133e5ec87a7019e133a957cd91293a1952759c66d110e3012340cd910caa4abc0e893a92489133e33d8b610d02197459587e70fca4f643dc882d066a4ea408185031462196c24284cf09a249cc99a8721029a276457e8c791ab12876aa692d50eca19b49778eb28c93553433687e70fca4f645c68b850dd64b543b28767167e2e4c5cc878522be285420e8a1d16c219242cc94bd1f320c7459546498cda1f9c3f293d9083a2e345c286eb1c6a367c6a387b9167e510c1bf83290c91510e5b08b8d170a1bac595831d105a3e64a2193a894cb038c532554da5aa1d943369415a82a49a25f5c64517d62a3aaa5cbb924d34ecc93488809f333e645b7554986021efc6f655478f6a08c438a554584761c52aa1cb3d1b1e2c12aa0cc6910c21c5416483f6aa7308e4a24553788362202746cd351d1913f604c801d09fa05f432d54e79d5e1954a5fc2c9033e01ea43acc0510ea52f62cc837f297e26fa817c7e5297a2eec3b8865702da067c817887510b952f63f387e510b2218443a8e55248a49b402094bd29cd54b6092926c8a2f145ca965535964a1bac5935521a2421dc433b9520a82b1f9428094e51de25052a94c6d902253b663f28ed8aa4b3bc49678652aa4305b432b551983de1b82a88c5932a221e8c7c59513857a2f1aa88c5031b2254649bb55038b265384a8854ed84660242a72c5011425538611b8f8aa9bf21e486dc7e521b550ee64a887d05f24e9c20e943aa1b721f417c90daa987140454752ef85f2166469a950718264bbc93654bfa866046c1949244a9232f4c15f83fca8ab07340eb8152a8a31e148af543ba5ba44cc8af5439908e212c1e69274a86f10dc3905133802a005c89989c497d713ec5f54a1d8b2619c43298771143950562b680990abe4f8c1db84cf03361b822e7d4090b9d4eae03b852f076d4e7e20c953f01214cd60e4819b28754c660e49408a60340441e992dca5f30ca497c517d9a8245f40e99408a5e74ae43bd8e9b0e292f9e2808be6a5ab3444336526988364f62724c3311c91490e56a91e191f22b02724c4151c924c028e6c017003227121eacb45168e2c742bf83d4a2c72cec59a8b3127d2354289ecb5d16ae380c5a25109883621ea86dc41d24bd34d635d81d703a6196ca838d349fff105c78880929f5b50e47cec5930caa50242ea4f5d8a064732518c59f14613d1e08c80409a2322343e786ab10f10b4e60089f50f7e2adc16987f8993f0a747678bc713f5299606d89748cdb03a45cd43b1a8fe45f2074c0e907622e12096cbbb0d022f5c42e40e9971a04b45c987bb14ca2cac074866d07621d9c13387651a221e0c5dd87a71e8e3d7430b8fb509aa406c07884d908d232344fe8c9f0d26215c4388b3f0802177a7aecb6f1776060c3c18afd15ba2a9453388430c5a2d8407086eb0afe2f2423187bb1eba26bc4ec89f1195232c43fc82d3060e22f49e288c89ebb038463c8ceb1ab21c7c3374f47965616643539525167e0f1c21e4d118cda19d45c6812d172629941d8876704ce1d940678d1110c20f14988843c9e2f358445f4ecf853a472a33fc67f2622216a764cf2d1e8d36e60bd809481d3299433683b1025a1d9c3b28b8d17262cac6dc80e8887b1eec3758b2b154a299c59f8407063a215c5118a211a8e24ec4a68cb11a1210f4a13839d017a07f416c8ada9c6319fc42c4db9809e18946dc8e31177536e633a87bb0dd6033c68884d526222d8459f831d10ae288c6a3893b1a1215fc24294bf16dd03a60968b93171a1eec1d887650ece013c33686750c4a36e43c18bbb0f4e03a459f8857193f288c5128e351a8e27d464f40e983de05cca6f81af0d521ab407493d905460f0441583370cb2140c0494db99b7219b2747c2c9058a0a1a718c1ef03520e140aa4d939a7e2cf264fc7f70ac21bac3dd8d9f193d34fe20383c7063a38c2532cb8d025a2e4c3dd86eb0cda0ec43b287670cea34fc03b8a652a622cfc3c18857144638d437f821307ea5312532c67500ee54c41fa8075065605cc9ed8fff29be0bc415286a90d5a299269fc6751776033c69f88609b0318941c580f503de3b2269fc67523da44444298d118ae65482602d2d523d92f9e50991e095c74bcc33c466d825a0ec4a0042998b2619b407c9513053219e24e0c3410e0119be03389c10cdd26fe2cf85a11a7d268e747945092732d7c0e28b628f532db40e28b708cdb187c90f4299a5e60a62096c12d173516ae19b94e08b1f0cdc1e04397901e4e7c1cb457585e20ef21eac31d12650ede3298d810cad0b566728d9e84ff3aec3e98f168453339467585ab12dd062600d80fe825b490c096412f86662b8a096c5750ec22d440c48b99171a0ec45c286eb15ba299c13f85a50c5a08a44d18b6f025a2cfc77b8a23144238d44a18d47192a367c8f1898b0f720f543d48b2b29825172096c5750ec22d445c683b104fe268c5b7848f0ce2164ca4b822903122e142c783b7025a288c4e685e9020e0cc47ae9244825b2cac247867117321bac7168add154a099c3f7886910da1ee43e38fe70c362bf45d4840b1186109c04489bf133e24e4336895d130a26bca768d510bd204bc096882705aa1e4454d466d973216943168ce5192a478c6a68bb50cda1e0c0c18be7180a01ea650cef716351ea633885930b9a45f407d8ebb00f61ea4602c3112829) (ReplayFast.packedGroup 6 0x16842cf8645288252dc1659486899f20b41998335296e370428184cf151e0dec17b8a34a883197441585a10b3e2faca5b87b9053608441229429177e513450a8a0f1a8e31cc55b88571711505611d8f8a89fb28c427e84b0913f516c44f4bfd97fa21f2a07c5930ce218642e6489f8902227c3ac838306525324a848db30e2a16842cf8233281d500e2a5851d0af54ebe083920ea1070cb484153658f764a4a69ac75929920e0c1948db32a1216842cf87151e0208cc517c041187d0276517882f10fa21e469a926105f20272975d4b914f5227e24092eb0ec636ec44f533588c22d52975c89f108a1da42cc84810c22268c41650d385860b141b1489f908a1204316889f14d62b845ca8b8716c62dc4869888b10f21ee4340920116a5434e5c38845172a2b8453584810c5a2e743dd868116a61d8c86946818afe1184701927d13b21e243c38680a1a721145ca8b9d0f76120458b950b144a27d48698d8ea403188c678489f8902227c5ad920116d215fc4228b8309022e24975876316964c6624791759c02114435087bb16722b4454c8a5b28ce0f349498857296a39843c6878b144628843358d47129a22f4393917507394bae4228b8317121eec59c8481161e4dcc869c78321a5227e240889f24030c5c4458bfd90f21f9c3f28bfca1732cd493f8b30a05f1e14599949b22792ff620e922f24da30fa44fc48117fa1d8c4228bbf113e31be3c281c516ca42e45aa489f908a2efc2408bfd071a1d8c3758b6d172e2d7c9f28b4f27be118463783cd080e4804313902f064639843dc889f0f064fe43bd94c3057e4d92900c329071a26fc41643b780ee01e427d86732a4a0eda5fec84509021da43118bfd111633c273bce77108d2ff624088450ed212d42e38bbf9c622d0a2e3c6eb1b6615f42d0859f296e07cc8698783113e071458c8a6f155a2d949b9915f0f7a285450b8e35127627d42e3951f064a269422d8bbf0acd227e3758b6d172e298c5508ad916be2ff4943915f0f8e1f143508a15175e38d449d889f0df9434e1948f01187e434c0eb9440a39b00548e650b9a806355282bc7e525b93ee610980d51af138c67dc8b3c908b12047188845171e120451992eb09021d445c8875f164e2b5454e8a5f16763c34a6a94d2a05f372c49d9500908b120471884810ea228cc4228b890dd62d0c3ae8b550ebe2c645b288951b760a5c6209201165d21162408e31108a2d8c2408751170e1bac3ae8b5316821d7c44a8dbb16e215fc6208b2d28c20c748174845890238c4240875d1b761d443af884514b62a645a58ad116b62ce45878b690afe42e4592831d07a6519c1598e3b128624ec03583471f2e1bc482b4f2fa292352a422c4810eba36ec3a8875f0dd64bac4228a47157a2cd45828b3327d22a145988b1b24ee123c230943d07ba28447eb91eb0cd254f2422c6eb0ebe1d744228b0707aa3cbc58e48458ebe4bbc1e686eb108a4b565858b21063a3732422c461079a1bac44a875f091e15fc7eb8c1125aa2114581831d220d4bbe5278ac5151a2c2458f8a59080e5352975c4810eba36ec85cc8950ebe310279ccc792171310667883831b66189c2d0859f1e72376a422c57f08c21bac53889851306339463c8f2d185a237462091e30dfa361c5408ab91c0654bc6a8866b108a219c94452d595d62ba4900c31d043e40be49989cb185131be2308d0f063624cc4e589a1185231bc2d94d0f88c20d7c1ae80d50426343a79cd19d1d6708140214e8d891e3f5c20383cd0dd627644ef8ce5192a25bc4b491e306a239846a887c725111a0663c86811b0d38c62c98671191a1864a7c93190ba11a0634085b29b771834517c599022617e404584ce89e7026403b867309e60eda50ec5930cf6399a43ac7b31c611a060ca866e8cdb0514a9484cf8ca64bac32d4481899e532433684810f3e3b6438a844d0d0228343bd87e727b2107451746818f3e1c54a70822d17b24ddc4fe92df0b4213eca734481899e532496a866d17321a04415859f0b4227f443a8a1d0f721f943f393d9162a2cfc5c99373083a1e0c38a8481040a0dd49d7837c943b287443ac4cf29921a042cf85a113fa08b438a912103061e0c3ad8b510b322dbc2c98b610afa2cfc5c692d50cda2194316848f17322e4c56e8aa514ce501c8af89f5142a38ec4e6806b1aa2179c0e18dbb0d4a270c4e388bf084e1efc5594681899e532433686810fca1f9c9ec88751b221954329817702da13ec4fe807b04623e2a43ac66d25aa133ca648b990d021f943f393d91d1a2d843dc8b3f079a2e4c5c68add154a299c32e884b142a285c50789431a8e27d45598eb316de15fc43a8b151b664dcc83c8b2b0f160c747cb83471266230406d86f111413ace3368d3510fa1b6409281129d1b5444a4746818cda552c26794c9143a540c5cc8b8d0d0221d250ed2d50cda50543b6487596c22dbc2bf865d167e0f344258a15139a38ec5528a670eb62d44900848f08a6179c2f08d7b038621d46d98b2a90eb02cc2bf83cd1096285471d8a0f063a356449986f31e711a063368e8d1de21e8ca7294a127b119261919478899f553496a87670cda1f943f38649099e20ac2cf85990b4227f43408875205d1a065ec86450f4e521a267c6491d661924aa6866d171a2e1437592d50ece1d9450e8b6f099e1f9c3f2868127b1)) (q (ReplayFast.packedGroup 6 0xf5604e8895107100061e686eb0002415c0708347128a24fc4a18c0112660f5455f829715922a4420382b2a0af2c0453c8ab115de2bcc20382b31a8e2afa7f1d0131fc60e7a54fcb5b163e2d7c54f8b089fef24e45ad4fad81c23e7e82d82b29f1f15fc3758ca5296a4a1450a87c50f8e1a8471d893b119a16bc191832523113cbe2bf8f239dee3cb45104e6781fe0d7c1b093f9297d39466d98d41865216842cf919d1d66394255fc57f0dd624045f884611c064f3c37e87b9157d03fe061819d01fd2ffe30a8d64939f0c6c4138bff06bd227e74d877e89031bac2308cde813b120404e83970b2637cc33d882f0ba235042e6819d1776033a1cbc481013a0e5c441889f0cea259452e82cd07ee067c44189cf10b21dc432b4c059b1e2c0a44fc397013a12044418c04872f120404e839709b7224433a8f9e89a742144f787fc872f120404e84d3072e1fbc44f8481013a1da4448867512ca136c8638858872f120404e839709a71d8c1c388910cea36ec2694397913e02741cb8b3b17162e4459394d312861e6469f4397913e12041cb8e670eba5352733cdbb0901337e7c785ae872f227c24083970eba2cf45c18b2916264f9431ac6eb1e450e5e04e84810ed2223c31a8675072e21625fec4611421227e240809d108b224433a896510b244442918529290a4eaa27ec8911809134e60889bf1ccd0ede4489200813b0edc5c7809d09a6532444f84d3076e0274a6485931dd654449a144d3908a027424086710c32503c2699075019e14b4a0e946a813b0edc5c78b3b108a2e2c24084fd17fa2c9c18e83d3013a53243ac8b11062e222c200887905f21f9492d95210e2a084c4dec30919dd02761db8b3b171e2ff459383d3063a13f42408b5d108a2e0418b888b10f226f43b18b4d013a11845b587e5111621e417c925b039a4bf4313910715f12ff624084fd11162ff24dec3b7171e21145c58b810f0a13f42408b3b1622222c43c87b926e513f61db8b5d09fa2c9c42283b717222cec24089bd17022fae3ac8202937b0edc5c78b3b108a2e2c56a8a9d14be12043c28d89142a38d471d82030ec62d346dd84611f522dac37e82210afe4a7403585b30cd6036c71344fd908a0edc5c78b9116ba2cec5c584811a6a2e043c28e2f16d615fc27e8763169a3c3494e9293250e457c335866908a21f0c3508a1b1ed622cc95544fd876e2e3c4228b8b090234d45c0878517222cec5888db31e1a0f34949830922be1ee450b8a1b17d627d445989a5085e15848a343b789020edca64940f09f9227e2c99511105a0ccc19a93a9137227a47ce865d0cf23fdc00844fd89020edc3ab84fd013a1d64a64889f137932b632e8010937b222c60894df111621e418b841d18260be43f288b514624db495693f1260200548d7831d140227dc79789ba916b21f443c9125083a415a27ec4fd09020edc3ab8dba89fb12041db94c9281e12041db8759113e2114a148845113e12041db94c90eae1d64a2794d528be15fc45a89bd09fa291c55e8b43150a2c1459887bb08a20f7426a91bd0f061e343c587152a7a084c4a190e089fb15fc3ac875700aa0f4c10184fd16aa2c643138389091e0c24036895d135e10cc65685e6937b15fc412831d148e2af45a18a85160a2cc43dd8451237a262c3c6878b1a8e54f245ac57f16362cbc7e98b03163a290c5408ab9079a52042039293296a123c5118a211cc21e343c5866b139a351c49d894d1182179c83c86f1073e02e445044fd87a6080ca2b8b551632452458044d59fb6262a1dbc481076e13f4269c67109aa134c8a28c8d03923eb227ec3b70902164c338940f1f5a41d481243b7876e120444f88450c5a43d418b888b080221e4267876321b61ee427e8b8316722c3c592903912ba26f4a1d44fd99be13f43c2909f160a22d458d509fa13e15fc1e687850dd6457c73d8a151c6a351c49d8cc90e460c741348b0289fb1bac59e93e516263c8c59444cf8f7213f420e841b099e1f949d393f1002a2712267c7b9263251043c284cf2171510e3f2936ca8831bac59e8b6d27ca2d3c5948e03063a3f6a98cd02f16bd43d62408599013a541c3088123024a17e424f849b24e249b4a5788310836407204ec599013a120284fcb21063a43d266fcb5f299e2cca267c7850dd6457c50a8a0f1c6a35541ea43b7a94e211466f83b728823bc21dbc481294e1d8c66f83b70906133a66fcd9109021d8c44f88450c5a510c714948f00bb2efc02e8c6f16b62d2c5c48b690afe4c6202ecbbf16da2e5c5318ad916be4f945c18b4f16521bac2308407063a3cb46e58cdf279e28843c885150cd6427c02e537b8c024dec02054a7913e2114364d4d528522efca5386c9171153567de8b96a97b29ac5708b95170e2d4c5b894a10d01529e0e294a384062c92a50cb950f762e72a4dcb830f762e22a4ac099294513f65358ae1172a2e1c5b18b530d022dc2267c481099e1d8c4228ef11b7619dca2084fd288620b2a47ca6b15c22e545c38b6316a62e745b887bb0d01337e5df944d142a283c71a8c7324de0c7449d93e519be0a5aa21c333066a52daa20c82b0b42167ca5b82530536529a937d26f164928d629787b6899f12042678835106221143b4889f1de219dc51a8845105a0ccc19a94b71462140c265865b292a1b9a267c845113e3bc433984cf146b) (ReplayFast.packedGroup 6 0x4afa78ec8911e3935062cc8d40a5431af4a0d51898836462294fc581268d4a2619a92ca9eab4f1c7aa47b191261ec472b9324a4e31f7c44588790d561ad443d81db19ee1cec92c82f10f024ae429192d0a3e3009c8f84e6fa3ae39ba872c0a721c948160bd92a0a3e701d49ff51d5863a4fca193c69f064d3c7630c8f1c9faf12547eb51ab812e50428cec5912831464e2c8941ea0cb006483251898fd64e6a82cd05927990b7619d82dc84971bcc1255133803244ca8bac6ad2a4145ae19993fca2934e540a75147882a4ba26ccc31d1b31268e41589a284ff01d413f4fff8fce3ffa88dc31d291937066e08d90a22f0cb499350f58b224ac27dbc2631f6d436e355916a9fcf19ec7f34e2b865a4d5a1d7c3af1c553bbe0e491f28be717cc77750c78886446a034c2cd00d142e605180a50865092e3df824b0e4540c63df91b10e453f6e3de8bae90e310243e38870908b0c2c217463f8f2e18fa000c09d00023f6c4488675108a259442c8e551776067c0d288370cae1b9431185010af540be3cf870f099f133c3884fdf8f3e11343884f7b880e215c7bd90169d83214c76091109f9f18442fd8fcf0bf13f6e0008f8f911e46aa000c001013a183441e8599061a17ea733c239298935b62c58d6c9c3308cc9024a498c524a7a000c09d14920002693c895213d00060008b8f16c62d0404e8b2d063a0f1c6938ac315fe352c49f8c731c32542c5ce4e199116537a5f4cbe91ca136ee3138dba800302740008a4987060ca484f8ac31a8220f47338a48957f31cc70c48fda426215a45ac62319ad0006000809d1a4e22d45618f8f11fa2bb45238abd16762ccc5428b4316362cf41ee89e9142a288c1598d4d20fe44e4204866923a927a60708e3b128632ac7a8834c937f0f741a38a9b127e250c3c5878d17ea54f247ec3cd116a02740008ac31f1e349c81689bf164e2ca458f8a4315022ae45978aeb0f7615fc42b9293296a288c3c1878b0f1a19743358e3b0e1e1c4445e8d91089e27a42d981f3040e036444d877f09261bc427488fc937f40b4561831d1f5a080c1c389bf107a20e441686d9066636445008abf13c53eb618e8b65157e2c02561c627158522d64458001013a20dc18b887905f2107431388b52886107443c82f9013a0f343f2902d255a4e9c8d793f1063a2afc5004d278002027444a8d27243239427c7cb57166a294c5648a9116422dcc6d18af29ca31e5c3878711285a40c26ddc3911081368e2038fac9a4f22547794d018f2e1c3c388942d047608cc96f4be98f2e1c3c388942d046e08b496f4abf81c2441c6808d98913f08cc60e46c98e1e133ea1682aba962227a02ec38f20b10006000805d099e166494784850c1a2e1c5c78b41013a30dc0a4cb9d172a5284a418d0880bb00045b18b710afe2e3c5c386eb16820274316805d173a0524a858a21297a3cb43118d25165905265b88b87171e22540a48b5305060c7484f8b2c850715fc3758abe82932254311884102920a0a02ec001171e2e1c5b18ae114d60274316888b10f21ee441b862316a61a045198b94800301740008599251e18342fd82ab0d91133e2cc860d0bf6133c94746c996762efc267c88b24e10aae02e8dbb00ba166430685fb251e027424d82ab16ba368c4458b911e1a3f7c0918af913922b5454e8a5f1f5a3bac59342ab80ba1834693405d80022fa402e8b8117062da42bf82ab0c462d2c24784cf111645d45c442ab9702000404e8f8f16720f340008b81013a210484f86c914fe2c9418b831d1a9610044a1919280bb2fa4000809d00ba2cec93a8bbf166a222c43c87b924fe2cc43118b3b1d1a2efa02ecbe9000202747ed805d17162dac5a68785079a15fc230929d22be19ac3348a15141e38d471d894318e631847d486fd104a39444458b9108a23c342069287073a1a841558f6a9ca340bc84f8627164e32ac57c405d9fb6000404e84cf11161b2402e883d0c4e3942267c001013a427c02e809d213e18b418b84cf10f1427e1c18838a10b189c6b24fdb9fb6188c04e8ac29fb7188c5f48001013a3f6c52f8a9d15aa2e2c57c8785079a212450a8943205e222c5c88f0d1f5a2c9c1c18e509f5b0f3418e8faca05f2104678838729a53f6e3118d27800202746938f8f911620f4364c38707061b22746c88b106d349e04e883697d3000404e8b3316ba2d6c5af89390dd61e145b283cd111621e442487b9142a285c8178e351a8e27d431186fd0e421fdc22784850ac21372538ca37166121de5b58b2716222be482b8b4c8003225404e8da300010f560e581f080030f547ed809d07060e1c1c4800116724fa458d8b0515da28dc43b400187aa4d041c4838707063f6c1e6800117022dac5938b1115f215fc18e8a37220e2d34227862317d100061ea8383079a3f6c0008a5b15322b4453f8b25063a28cc5c494671f59000644a809d106e1bac1ea8383079a0e1c7ed800125aa34c2000c3d5070e188c1c183cd07123f6c44a809d0afe28cc0008a4315022ae45758b1d165e2c0c24784071fae29c47468f8f130a260ca97866b0cd24a242c448779662188c1414149912a15e469386df0292445c272844110ed0a0e44a85790dce1b7c0d38ef103e20264141905b8f3a20827edcb3316b60e0c1c392ef1fb5415e2bf8a369fb728cc5b24abf9fb62afa000c31d0001)))) (q (q (q (ReplayFast.packedGroup 6 0xab2001c62d0d261aac4bb86a906761bac13e834b00063bdc1018d6314461d644e6895316e253bc5a949539dee288464a915f0f061c3ca168d2e800725dc5b98aad172e29bc5728b9d16aa53bc00189af192a0d421a5c34b12a6358ea338b69169621b4524c39b29dd0d2e4a98b8884fb1bac31686930d5625dc19d83f9104a1aa4356862304fa292477b8203144628843b18943192a253431f86d50d961b4c6b1834b078e352c91e8afe86970f4c8af87830e1e1c4423a90ff08d6084c11b822d09ca0d2c03d803f01aa05c40d74d638de61bc4375882506762e1ca338ad11532296c5c18aa707a602a480986690e5132fe3118a7f870e2102524cb73173a2e241e38757247a3eb213ec6230dd60cec44a875d1082292453f87970c4622543ae88410af22fa44108711002e0b0c13e823c94ff1bac5c38ad11532296c6d18a7e94934e045c489c78f2e2fa229cc10f0d561a4c29c8b5d16d62cec7978b908a73043c35586a90d5a1a4c29c8b3527d24b741688b4316660cec31689c70cea224442c885d059a0fdc0c181a514922cc4a7789b318021e6465f8b3c94931e0c4488b43157a291c54286231a261ba459e85610f761e7c59c87f713e627bc71a8d4718e61bf495f93c514c23f524e3c2d1157a291c5428b41138e2cc424794ef26963f5c4d789cd063e0c8463c8a2300d621b42058427175e265444e84ef08a623fa4e3cb4107ba271c59e8e310f761d5c4348a23158627a457649c78c462d041688abd148e2a1444a8be90eba1e0c4208bb5142a283c49d8c73063e0c844368389070e102c5768b052226162229cc10f0d561aa43498539112219d442c885d059a0f1419d8e5507ee06940d48f8f1ac629242bd86e90c4e271c647c31d16e62db457987bb1a96323c6a14a499122358c18e8ec9052e15fc9f287bb1a86080c5118a491286352c5794ed38ec620da764c6231ac60c74499893f0c7e304418e88370eae10f44e14d6396ae2d945af84070f7621cc5118a291a8e22cc81d8b090c7e262c5a24d138c4643f229cc10f0d561aa435686930a71271e18e857f1b5e123c9ef8ec916a914e618e862d12ee14e45648b7314a62a445b89285080e0f1c334866b1dee288c5108943127632544a685850b0616a4809839d069623040fb88a08a7315fc18e853907a624f4499896f12d2283c49f8a2129de457ca638783138e2fa47918b970f0a352c5c4923d16012fa644a875d0af2344a4e3cef716a9270e6a58af685070c3c1414977863a2b145278b6516c60f1c9428407250e3bdc28d8a21192a25347f149538ea22fa248bcd5916011a9600a80190d4923d644487dd10f51c6e00a8019002e27da352c017140118fe3b192168a8712cc4d4453996e23cbc5ce4517968e0f1c96a44b38cba302221ec3c7063a352c52c8ae8872f0b1440e42838ebe20620e1c0e1195648d41a5410f80022e341cb833b021e19d40e186eb170a35ac3cf8fbf1d5e364452e8e5527f6539c11692a28387043c33a8001167e2dbc5b0857f171a070c5c28d6b17261e7c52e8b9b1e5a1eec0feca2110ad070e08786751086000459f83c7063a2dbc5b08b8d15ba299c1cb862d03862e4c0fe8b9b21b6221c3dc87e70fca1a049ec8b5103620a0c0f9843d15fa03846a58945128e33ac7dd8bf1180223b44ae8517257e1c84818866f2a2a358a21ec62503da1b8a141cd9113fa168495741fd97262cfc1e3833b05ba10f20e1c675078e0c742bf8893050624cc5a8893f0af2352c36f862515f9043e000810f173200045c686f30de21bac59f8b6f16c215fc5528add14ce18b40fe8b930006038c3358d4f06a1000e37986f10afe000c3c683072102285450b8a0f139a27d463084b30bce178429c9365038514e62a385390ff5070e0e186a51386271c66684272016100c80b44b38e362aca001c3c7063a150c3348729096624fc20380028a870f1c18e857f1a9a28545078e3b139a31845f088a111ea24b4804900b02ce06fc2f244b3878e0c742bf8729114a22f449f894311ee24a444d8c6111ba2854804900b1fda150c96541fd80022e1459f8b6f16c215fc5c68aa515ba299c1cb879703fa2e6c7eb8d3f1c76250c259863f01c619ac2d8463f878e0c743948669296a2f8494287c70d42115a259c79700022cfc1cb81fd173634fc4a18b6115ba299c5528da315fa18fc18e833b05523d649bb8b1509662fa443fc6250af23b4a394c8bd22ba226a0fec797111a1f3c43f88170ef24bcc2bc942c821f00045b08b3f17320c745b7857f12de26bc4808c011052254c4998a0f12760f1c5c68aa515ba299c3168849194a0d443c1851b122e2edc83f88bf114a22f446088df11ee24a44bb8d3f021e4b2c24a85470a861ca4805911b03fa4022087c31d0afe25bc4d78d51021d4b2e1e38849194a146c18e92cb037e119e2029016821f0c742bf896f135e20a44a98933134236bc7cd84932016119c80b85b3080a043a48bc001167e0f1c5b08b6f0afe0c744998a0f1092329428d83511276288c5c68b93122e0f1c2bf831d1266283c4248ca50a360d4449f8add14ce412415b8a18a5971a944e189c7117e109c2019012922f2a9456e8a670f2222fc48b8b9b10ae3bdc3e386a11fae2eba764c7bb1d914afe3c48221184d4ac65cc902f170947c62c091f0a26f420489b52ad8f3e) (ReplayFast.packedGroup 6 0x5cc32894db20da11741c182531a82280e3b48ac293ef0cc41358fab296e05eca9f865b0a0243fa4f1c82b28e2489c1c4806e8c87167ca06864287730ee433b8ef12242322c9c1829d25823eac28085030ef654fc04987ec87732fb46c883b913c605cc328912129b5278e1dc8d9117da1b3433f86570a0227220dcc1b9085927264159319080248fc2088c5d145e27dc01080351402272450189ff132e27ec8058c752022123c1c483dd05663984a3b89e2a633177c321c041244d0ee66c88bed292e195480c8fab105a0ee43d1864285971c4c165870ea60352f45c752f3852605e4a9f85df01210a4e04b80990525271e1c88ee88d9b05e404b8331082634041e190f72a7e046c77889c70d9919fe448867512ca19fc1f893110a52301c37286df29ba189c0f85299964e2cbc596929916494bbe03b80750f6d4ba617b8780a5ab296c54c8ad117954b2e02280410c014ad608f838920863d6a958c41f28654abe187825705194a8e5c78b870dd630a25ffc75f17fd15d62ba83c0a543208440b82ed0625499e84c82b2a46b038409c4c23871e308a919c1a91d5d485e61f8cf7194d3a0e1c38e829d130e1c74452098d721af400b92a0a2bb0cc42089266a1ff10442099064a1fb0b2412150ed854a3c04905877b1d92140417c87eca1630b2c121506d859a0ffa51ac2cd1469343608f8d0ca0a314b42414ed38c223b4a821ccf706f1402e020804306f13fde828884a9a1f1bac6874de99fee37a27ffc173224137a63d084fb1bd250346974ff78f424ad26d5c23927c130362bf8daa86970d2c5ae4a358f6e28d46064a2fa05a09ac0218a2e8f571eac73a4fed865608cc9864fe380ea08ec60f4fd5a46627ea7d6c38f1e5d37a63d084fb296234bc6f4945909e2196c0bd94da9f4b1d641c692fe9e5f0cac903920906be08ec07a807a8c831e7c3208ef98e2a033c38849d19f2649b419889d09d930cc41ba4ea1892653f26d8c8b7117a013410d827494a305cc1e149738ea240d2360c6c1083221f243ac875262111968588ab4886f1eec6b587890f0e0c243758e351a36351c3808a511a124f1483c843708ca25cc4bc88c91136019c205832107b633ba6b5d0ed1b5104b6096867e9acb0c043fc467f8cfe21626b1c4191ac5344e689833902f646526b1c1790bbe025c3608293273d34fe3148d358ec63592149c5030525344e3f382a31ffe140c3c04d018bbe0cc41bb837d070e0992650c86d10d210045f4c7b91e21271e28182a5012113f63d48b6886973fdc5b2428380021aac3498283166a2cec58d8b3316860d2c27e8b3d0f7621a451189cd29de2cc447ac3830b8d13f600089c7069700043558b330d521a4c27e8b3b16721bac5a18abd148e2cd45428b41177e0d2c59894ef1b6e26bc4e686691c5a3254511802d0c9354ec436434b8eba23d2141c34b050600043558be90c91323e3ac90f098df1d6463b4be98002271e35487511a0223d644a86230af221048fc921c8c930e0c69a8db3158635022e3c623143d0a0e1a585c7050613f45c74283970200043558b910d5a1aa492d8693250e1e0c3c282831715171e1a584fd0b8d18fe44891ec8b8f000435586a90d5a1a4c2e38b7316e22da49b692870c7e1ea2141c8950fa60a0a2e3c64900021aac35486ad0d26271c47a85c6939f1ff43c3856691eb3bdc51189cd0706419447a82f5208630fa2e3c0010d562e745c48b9718de12d43118cd70b8d271e44a92191881192627e80010d5a1aa435286ab16ca1a4c5b18ff7250e18fe44a87d30f060a0e1418c408697000435586a90d5a1a4c5218ab9164e2c7c8088b2f05a2101c31f88250dd61bcca9a84db06962cb45948fd3079a4a149438d430f1a19a43358a21117a2534494906c8c7f00043558b2f0d5a1aa480882d116422c9c349863f163e15fc55c8a431942288c4e694ef163a48f43248aea8c7f00043558b2f080e2c7c35686a920222c9c3498b25138e2cb433a889110b225943c18e55059a01ec0d289cf10e649fc5128b1d13ea344c594863f1809273e5978c091fa519264e6893b0bc232a432449c7a50e07143c18b2919422fa45118b1d139a53ba4bbd1151059254e71d85b091eb4074a82483f935e31e464a896f1b62273a369c75d1d41070e20d88f4821f091422e40e98006043c3558b9b01d22cfc18e8b6116de15fc5c68693078e20fc37586f10de62e144a988430cea35ac3cf92b11eba216477c86cf0da6080c69f84e51c76250c02781c315f9254e5cd8407078e0c745528add14ce2e6494392851dee146c3358a231442250c64a894d20261ca241fcf23173514e61c293a48007043c34986ad0d521aac29c882500062cec96e86eb0de21bcc59c84db16822d0c5998abd148e2a1419d834b167a1eec4348a231442250c64a83dd176a0d446a6907f0a361ca21a5c9c7069509f63118fa48007209435586a90d260cec00186751122259442c83c5059a39541fb81a5181209f45ae8b911dee080c51189431a962be4313883f271109f644888250dd63e1413e89530af61ba43138c8f0f3e1bac4118b831c022d2a4a9cf851122344c3cf949b1a86288c1018943107e270a13ec79f16b5000e41286ab0d521ab4349862d12ee000c52f8ad524b62e445c782d11e1a4a14943886d0cd219ac5108c95129a404ca7d88c51262)) (q (ReplayFast.packedGroup 6 0x12b443a4ecf983a3d8411e807908f5379612d838724ba39b269cd36114f533ce3f18780980b0e3c5364a518fbe496220bc417258528d6a3a842a945f023c39bd2710001193e69c80168993379443440af852e3402047c08f000202bc3a2812d099234e451a80168c9b1e0c7c344c98002023c0578745025a1f3468c86ad1bd2294439b412d8ab2157439940af825a02bc0478001099220ac2cf85990c9a28bc3278017053e0f0c6f482f90e9612b47834a2f899220ac057808f00025014751874d0e7e28bc67944c99f56132251ac1790c9f076c2ef44c98002301439f874d19f602bc0478cf313ae1f8c15187810c9e140c51a84c899e71ab4a7b80152022496492f900100421ee489991bc980b0004057808f0d5a21d46f48c0514a31f8c151878114a2140c0224c058d5a53dc00a804293ef0bbc1798734815f023c00094e31bbe0984a06408f800202bc047491797062bec5898a37169d19fe5cb8d8f163113de5b2891716e502be7ff85010fc25394a068ef10ca5023e000808f112a1d143e68d190772322c27b8599015d0ee614e879d0ef502be41b86230959023e000808f247e02ba149c4c50dc102be9798c04811f19fc00089f70e9a1cfc057859f0b422a4c01089ff13f627144dd87b90f0a0a4c200808e8527167c2d0809113762714a028785237a0c248088ded078a0ee2057c00113ee1cfc3a6867f015e322c67d829319e62fb4767801500d2275a679ccf30f721f8c808925f0032400489991bd004133ce5498503151d27de33f80011d4602bc6458cf31bd254fc4fb80430f46140c00c87e3151d33ce0008ea305270a4c67980909dc701dc7714fff8a021f8460c4f018aae154c6bb4edf9e962c62751c59f0b42010a6f4c87519ee304c39a4dbb8aea4812021c043008a1ce26a0c019002e4b2a680cb6516aa2cbc58c8b01146e2e224fbd53f25e6275c00c8017008a27da602cf110fc6005a4fbd391224d278e3d38860936b0e1c77248758e7248bc39946cd8fc2292a324c5570aa61cca323c7350ab61ce2321c47526210e9e1c78c248003000c3558001082a0c5a141c8950ebe36ea09dc38722b902be03c86732031000e00186a7015e0002001c13b000509ae8b98afe82770a0c311813b0eba30da09dc6cd074e0a0c31183b70706190c50f887521fe15b43548383065636cc13585010b423504a0694db054a19241ae83c106be08143238c3f02761b8243ac2830c460e0c41e8a1f076e0cac1ba83770772481c1f486730ae60d3c926836102764514354887520c91b361d388b5050513262ba91cb066e024a1d3c3a70506188c20984111d0626d436689e320ca1aa4209841120ca0cc4200826b13ee140426485a1281a0db4a6d82a5216208424f1c283136a1b343118e8300a20e9c20884130eae171c1b68331105a09ac816911513c630143c187a31de237a468093809bd31aa42808ffe9a03404400b9001004231d48de4c058e22536c5068ede93c7497c4ff8501054a0844386920a936b0a0c3118e83074e10442098401247a30441c4889120ca1aa4264c9f70a02503460c90ed0f721e0c26489b517222e5c5c48b2f1ad62c624dac86b1442289464a89f510920f746028b2889932e3c5c38b95165a35ac58b43a7874e0a0c2648875812e026c19882a304d60f0c0bd89e31f56024a366c623112219d442e83f1262215cc86f44c98c463a0c19886cd025a190c83286a90ada54fc0938d0106fa05cca8e82651d460ffc37084c91f551b363118e83066230441c4889106ea0ddc32182651d46045c4da817320da3c02321c6ad0d990e9e99288751bd24c046ef83310b42190ca8b89b5074e05cc890947ca64b0a0c690c6231d05294619c8d2090eb19d443a43a7941a29441d353018d5a4bca141c2830005192690383ab00d2148c32b43b98656333c1dd817302f6255487942838c920a0c3e9864908220ee2518c86d096332644244483854639ca1dcc649013612c414183b905461dec3cd8ebb090605cc9e58a30a3e701bc1e14c418dae20da518cf111462024a324d30105062254620828323de0ee4980864923e6225460886cd0fa2415a8f9c28323de0ee49808649264a22541988c110d9a415c2b891f3103a0c4c162807505764c9a8f9c571112a47ca993c1f1078245143238ddea3e747cc75d46498d261aa435694f7002a497c8008017239a4db438d86a524b64e04a1e8959006a265c3758db729de38b433489af139a32545118648a64b0a0c44a909f05060ee49809325112a1b3482b85710fa2207a82bd1af200247349b6871b0d4a415c808532585062254795531986260aec16283baa6030a0c960c895243113de77884f69ca3007c7b043b985061d4444a8e89213e3942141c3b90007000c141526f853a44843bf49c98c4e37ac3b4883690ef21dc5c043b9877204b6448812c90eb224443a885c87730ee435686a90662377c816826b0c9a272227ec4fd16d545ce57c8afb038a2bda7ffcd9117da536c7ff865699173bc480c4c5d8f0a45ca4dac33107860a7c1058d01136a3b221dcc3310c5a19fc1dc834b260209ac4fb85a1296e0a9462e840121fe1404a6d87810f061ee4937886b191628841c18c951a82212456183c5222e1da2937cb9116e62d5493f8b88991721ac5118a211c6a32545da926e98bb1684a5b85df1d2a) (ReplayFast.packedGroup 6 0x44dc3eb89fc9ccb1acc30685fa83d3046c0f480f5029532463af8c768c130e247b48c91023e182419985591cca410a9f1cb9d294221a2932d0f724ca0ef29f0c6070b22401461040fd8b22174c07e80c1003a3084a1885fc973f18842cb8b9ea1f743ec5bf53cf90b621743d38e5881571e1c05553cd912230429e5c85d0f4e395a9e3c11f27d51aee35d807aa77b186470553ab847601ea9d3c4770c3a175c06a871304260d329d2c21f0f0a438a7e1c9431c762d946a580e1104e0c741a68b430426023c5bf86231a422c6410f8b890eae382c5ce86611f8616d24f6c489091a2ec2157cc270ff227b4157826929314e86415859b1d660d72268c4d100a94d463579350a73f22449cdc85b10b20fbc72b539599d625bc158834d0642226c1ed88bca71328e43c94f9f87ba3e7a99bc069266d4d363a68838a66b1d346f253079f7216ca974c42b085a0bfca754f9b9f824ba2471c427130215fc7cd85e111c6002424c52db8b0215fc5b3526989fa2dca92cc22b04a60a2a8e4c7410e1d43c62a8855d0dcd436e2ca859713f53b867708fff8c323f6607d83831a4a35e41af870b035a175a770c0fb00ea20ac9a6847125ca175276cc0fb071e188498381549c3b0c4c17382eb077537062c08b7e9a83224496d4d138722462a645c387231600025f2c73f0c8e4c72304c609174926a64158fea910b0f741848e1d08551cde1ee866113510836106882b0c8e1cd43f18771204a005a355d1210e2a08ec11992df0a4201ea336d51326ed13ce5b29335171103a69658b608187030c39b86ab01862f943f285011916436c2798879111a19b4689809d01d222145954d1397ca322c59f87e521b62e64355809b10f2350450d88b3110222345c984011ffe4bcca728b151de240e49c48b2a97cb2f94355887910fa1f9c20e93d897cb221c6898b3f1732030c4468b610d5649a48788bbd17ca1ee404e93d901d206c45958dc122ea49626e0cb6f171a0f345c98add14ce2e1437587852a92501c4248bf11802285466487211f3207e4a3c4d6383525242689cd131ac52abe3ce8aaf103136e611d87108cdb1aac2cc866c9a83457c3c18ed8910b530c64586ab0fca47246e08ee10a0202646d98ed929ca22142d0870d1de23f62645c5010fca1aac60c940d1916196ca178db897cb1aac5de90f10b322f940928d40a4b336cc2cf85a129da1c42878ce9f083649625f2c6ab02262f9430586d91b2212ba811c74321e106ce0d9818520454e462b089a4a71302646d98329205a50341198f011fb145de3c59176a1cb43944d2536184663be29abc2131e1d4d2e1e68b1a8fbb1f748844a9f953e2cca7ffce9f24b210742808ed527563ffa9a3c74d1af94d0ea2590f2a667111c256532792d2179a992c0e11fed4c064a69016a3031eb440d51378e7a1cca6a0c0151a8142068409181226d3f667ec93e2a4b33a7c3ef841d24b122166d9871304665032352cb5f110a300c20e86a4997342cc65c87f90fee45a455d4eff86523bfa60dcd2b04b64bcc9d08c1aa5e7096c9de4eff82363bfa8e7c03d0072473c54851a981aa46a22a4c48b0a914b2e5a884611709323660f823700f52ef63f3953697734fbc55d88bf079210aa4fec73f10e9220e01c88e290231d3480c46bfa2be2cca28bc517164105de5de8566818705dc06186ab111a546a15dc2bb0ef9119640882e70ef50c5e129837c861f119455c417d861e53c2061c6ab02ee323430b817d01863ed20bec6ab191a05dc84488830b2619c45dc8d9102fa0c5c35f80910b26375235fc01713f905f604b87e70d7e05f2839c04f24393e766358b869a232e1c6838b8e82fb025c689817c8d7f01dc03a8a8f0f6e140ca5544e18eb64cca0a1c56d0aa61b840a184de85971d0416544178ece072602884e082ef344433884170d561afc04e83170b263e740bb81c89f3b1aac2c9867117720c5c9ec87e724d105de6c886530caa13ec0b6817700f6448435d89fc8d7f0c5c68986bf1ac7358c9ec41c98b2619c43558d91191a3e740bb80911dd61aac2c986711772194c27d857b191a3e740e486e10c363644a329072a3832cc459c8e0316693e7635585930ce23e743388593177247027cecd9128ca3e72839c59320e535b66b6896ea58709146825205865237da8e0cd1313a145f684091c125553bfe1c0837697f306a42e74be78dca186ca8e46bb84621c422e7cc6900f621841648710882f3bfc20b86bb0b9e19c474f8593177219548be81d3143a37a22e7ceff0d763a7c20b8dc10b2651943389469191a180c0eb85ce882f1f7c35d841717ce2fe492c4eff8b2619c43558c8d1772364474f81d3095a33dc8e34a93972a363c58b4a1d8e0e033a441c8871439096612c93bc8def48145ca43b1888e1cca18bc3170b2637543ef902d1bbe2a4c2818eff142644940e1867911061bdc1d8526384b60c5218bc88b062d481658b8b871682498c59651e5863a33ba8e5c06f06f944ce5c589a516211afe35f87e517cd3a762008e9c973f03b42e94ae38c42164c90f80f9071e2b8c310838f173e033c41e46c18c3a4b4a1b3c61d19ad0c5e89283170d8210548e489d0862f164c18b86ab013a20e41b3882ca21b41d43c050ff871a390a876d4d316753f9e8868fe692ff1d5c4bf50b188e23d8280cc7e323c93ffe3f094c29e0f))) (q (q (ReplayFast.packedGroup 6 0x47e427386db06b2175a467c79f10b21c3c2958cca906b1fc421948098c1a382a38dc41d0069145e42e868b1d7110f619d83c7068a233c21e94f2876b4234586436b912230243cc868b1cae216c15f8bd30fa61f4401a880906d61c6c3d883b5165e224400c8b1b181219d45918685163e1e64344868b10b6395c16282bf17a61f3459387d10fa6197482d88350ea21d743af8b25163a234428b86971b6d234601a92a51c1a072c26a8e06901319d4342857d1d0218343598e650e36072c706436b91221e64604868b10b6395c16282bf17a61a1400c836b063a0e241c38b3315da2c1438d905b0ea21d745388b3886d722443cc8c090d121a2c33a885b1cae0b1415f8bd30fa21f4c01a87cd0f720f1434287b100321c6c82d875d0ebe1d443bf8505089620b41c4836b1cca25bc41489d9129243b48e08809119f270c5ad4809887a44f238dc891101231021dac8911812395c3cc885b057e0ed22d1c38306bd0b0644882c08a5f1eec46944d58b3617ea160c3ed10ba135416080c30cf6023a26ac3ed10ba37d4195801b1d7201d40d58a6885830fb442d885d0a5e37d41958e470582396403d93430356081c53444d38656166c416427d9e8a112439c420fa2ee22fa09bc04929fd0116412831f064222847b188cd0f8e1c8a021c79f2065006600c939a807f15e43b084e4806b00549ec401997ae4f2a00ad26d026e011401a93810086224492f8017002a006401f802124da3e4c8008203061226e4198837d18ea10044358f4d2321010e021936d006a4e0400b8015003200fc010926d1f26011480092b118ea0e248d7820f10ae26e419890ef06f9083e1c480210612288c5148e3b116640ec4dc833106fa10048c8842b13fe0f1442e8f1d0cba35645004045806a0e1c958403580864db400c8017002a030c4458acf006a186431386231402168c8d7827d0676291439b89ff1a6e083c02280170032005450080e10e36010c9b6858709a6271423086eb220e374c5e444d38eb21e7c9cf902e841f010c82b8c470f3e20b4107877e84fb49b409bd217202100d64458019002e005401a9417137500d6021936d01862b3c2c3888b002e005400c803f0042265c4ac803524da3e4c528925b13a230fc4dc9011063a18d48e6827d18221c6c8d7848f009204dc2698daf231a135238ec16103c6101434c810b26022342269c3c706121bc438e84d3118e3d8c0b081e3080a1a640859087119d231e18e858702c6042406b909b118e251a269c48f0d2a158c26941378b0e368448e8925185a237409b87251896042408586f11efd04de4768969026e17940ef869325f9234e2ed86971e9d21be2c386971c010116528925a8087183400b8019002a011493685ff0d62006400a80171df64e0401f802118ea011493685ff0d2620ac2be89fd14023e4c61f922706f24ad48088401070e46bc437900101c2288c5148043061238ec4598831085646442d883c522a227fa021c019002a005c77d8599159e15f44fe8a01007e010c705925f296e198492a45438ea2234a01fd26d1f2630fc8088017003200540228997007e256401a941f235e150c4fe936d112a390430c92190e3620dc67a90010ea2496c4e2821f0dd633749c08e49066247bc1be925f0802499a724d3810032005c00a899712b200d49368f931372107c2038a5906fa250c7b782b324bd337600c8017002a030c7248a45159e26e42c38f2093fb181ca0d4543912a005c00c80151402150c958838724da3e4c61f9011283e46bc07089fd26da44040008cdd002e006400a8a01159e1604800926d1f2630fc808871b14aa47343a88ecea203005c00c8015008a3e4c3a2873893fb005c00c80151402150c9588387283e46bc9368f93187e4044022803f0bb244044fe8e4120ad44069c0801700320054500925b00022b3c34b910101c2005c00c8015008a00fc606848f1c821c6a880c001159e005c00c80151402197433091dc9c83188c8804543a4da3e4c61f9011283e46bc00c8017002a030c4448e49148a2b3c4dc90dd078e27fc720854326d9507e1c48c25256150763428c08a563006400b801520160cc4958541b8b223bea880c75d2201506634285d09c1f1a5c3dd8e0f10d1504603a829d25e14ace3d192b2a71314ac71f4cdb8c16336a7bfc7270e4a1efc7bf52ff8a4a14ac3724a078c363faa502ca07140a0a1a327c32925fd046608e81190c9e0102964cd0b1a9921d62fb81d910e947c68f888689d471d34751528980a2139a7eacd2b0952096c3a1864725e64a2402183331cd64b24a964faf8dbe1b9c4f3c1a703e125e606a80f90b622d92221c3871dd1064e03481ad03250ae603481ad0e2a064e29584431f5e01ea072c59508e217540348714816f3d747ea40ad959a030c5724009992a31e42c091a5108e16bc15c81930a3222f4452806711b625e44f394110012039419f938912dd002600480b70159504663c85810b5e14643c9c4610f25501e2c88bf71dd620b467d8efb08e21aac4d453ff943a503a8a0d0e32281488e30c8fb49e4f3c9c4d743b1876219249114ea38652379269cc59f1d4609847a240c194f6030469c53fd803e3d1214bc29701863a02823d047097d4fce3e688189d033a0496d8b56a7d7468c2d9904396a611845c34e81a5b63a02693c7451a4d3da63a2834293fb) (ReplayFast.packedGroup 6 0x2c92a3cc049061230fc59291bd176a1f0450a8a171436346c4fa88b304ea1ffc87491910436159420592d4a5374bf403b81a725351eae3a987aaa8e71bcc4b781ff0e4951ae5cb8b3d16f22db434b8ef6a8d3394c20f86e1013215eaa32cdb3177a4774a3950a18a6a4282930c7b917a546ee41d91bb107135064488d409d730f1428b4d419a823ae416685169c7b49848928e3d00694cc64489327a64e4cc2a2bc48528ad1fd602982c7871a08e4811828f058e1fd2a2cc615071e1d6439f8329023e38445679509241e082ca2a92a519ed1fd611c87f4a78312a49e0489f803e227aa2bc7b91e85512e4488d41188e0fd463454438eb235f2a20d1dd1bbd50ee189881aa8670cb41978090a83f197431c4a5da83e0fcc1fa8c6914b950c672b8eaea85f2d943dd87b116bd507e4438c46a7c703d49f14a5d9cae2972a0dc0eb27c70e041af4df59bea1e7c8f68c47001e06b435553d981de02423dac7b51b714f5e26293d69f0b1ad47c253d5871e189c82251558ea2427a352c7ef22aa1f7401a86b70d494f2e311888b0c1a2d145b2886f16ad4eae9d5835c997b0c241e68407197a36fa9acd1dd19f54cc63cf8c4710b206b403d82c90572414a993c7a510b2301c2958042a0c3007c22592de9f0b1adc01a4339867202425fcd3271279271630c8c368d7727145a1831d0dea1aec3c18f850f462e741e98d89142a250c6ff93588d7737c419d870f08f21aec5ce93a90cf641845fc8eae8d771c4410989c516864cc458080110cba174407b80ed0d754cc65a183d30e22084c6f88b19106e27143608b55063a0d144a28ca31ce322546df8b969be30e1c30c8ee8938b436c4e2822d0e2616ec22149c59686164c18e833b1ce22e741e993a90f06271438982131be253a24e2d12103061e5c5cb878307a62c642c990db063a2b945568a6f08ee2d545da8a15142e286c18491bd128627d445987ff0f723d642198edf0aca4cc40db8403117e27145c853a98e1e1c441558a0d273f431c2ab877a9ce31e7c7df870f0556283486385571ce14e5619d8b89070e3eac2c990db272a4e6c7c28b9ca7370cec7d5859321b64e049cac2a50e1e4a94863920aa7030f743c1879722422e5c5da8a1b11663b7c200936d9d2a067c2ef4fab9f5620b47b0833908e20242728c6470e723d14a098e50a6cf007c00d8eb30e5a1c423e8c7d10fa600d2001c5a514222e6c0018b7f0cc24f345ce4da9843e1bac6728ceb1b521c0438f83490a32116c4139394a68707340e5837c9ea73d4c42353018e9e0e1c311883c8fef1ef4a9987f68cff1fbc33f8b190a762692107c95f142a4aac1a8820e9d0f21ac5658a210cc232545bc8e8716e9116644e8459117d4ac619583c0a54b1dec2ab877e9dbb1f8476e526d8b361664291c77b0f02148c282525f86560e0c1ae835f12aa497c1e05267a3ba20b292fc0ff24b716446d951dd8b3a166c0484db587ba36d28c2c41123093fae310838f01f205424fdc4ab025a4cfa35dc5cd1fd611e489086bb13f5473604c809b083d3f1e3b18fc693271bac22d84630056351c2c08cb10f76342449d952710d207fc510896d189a18dc05d853d132547060ff86eb0cbe198c15788c1225e31943809499067a4702157d2bf0f120aba8e0c1ff206209328ddc82f25ad46be1228107187d46b65a78b53169607145a6518d9c6a38ec49d8c29068216d28bfc7bb22e1148629092d0a2a30cdc6cd513d8d8a00d2880c67d000143ce30c8f4f0ba23fac078c0f101212fb66c88bed0121402e0e293df1a093bbe0008b9116fe2c045c48b970dd60f7433091a5245a28547e184f2805f01dc771802f077926c65618627112a0cc4805800110da21a465084010f720dd41bb8f5b020e045c7408091105a39cc22582ef0ef209943c18ee904f609dc27e8a8f00ee3bbc87983c5211a21244d88a14a11b4f8c5c74eef9d4e05547718eef0779402e1988df710da3284200900b022e0dda753cea724c9416e194944506be29ec11783fca0af0e0c70c823920220ca49078d25024e17bc6d95033a2f648ea808c3290706483c04b81d704ca1172800c7130e2214b49014fdd8b02468c2d7806b01be03648d6494b8b3e252a2c7c2a50b1d3d963788f6489c3165c2ca809108ee13827c9c49d08d213727bfc4a91edf17e435788758bfa21d42fc4f4fa5ca4d9a7a6c1cb0dc13c86388870f047611e403d4efb81f61a1c2e84eb99cae47b2724c7e32041391e415917e9c83026c3f091ba9c3f1f84706c7e30069381e3308b66812b4e7439d809519ed27fe2d0859f012102560ed8e1e8127161c4ff40918122025404980349ba74c245b84dcf8f9a01dc3cd881b0a3a3c0a69bc16d0cb1337632e88468e93096c3a483429997189c61c4caf8cc22dfa3eccb610cc22dea3ebc7d90fae00d263ad0bb0c0131c634b8b7c8a27144c4d24c41973213245cd4bc9a8fe4f5432c4acf87023d6a534c6171fe500fe312804f007d29466e790de93cf279c36f4a458c365062515c58124f128068e9839b0bb527fe34b8a2b23a527f69798fd504b634ac60981d706f212a49d449d190d20b8c43649c5975e1ef46c749bb995e00d24dcc21f0d0a50642e680d5089e3f724cbc581249525669cd8c690d160fc442e436b86d620ea468cca31312368463884be86b31d5c516847712fe)) (q (ReplayFast.packedGroup 6 0x51a432e8cdd142a286c71d894311664fbc0f88a8114862ca45918b1f163a4aac7ee41f19b6a004459941a790564cd2017c60d1bc2014c2c8859923ba20ac2be81a7112a2244017838704a6110c502821106964a6410981f101c209ac5a9904319064a8a135d299069607c40708eef235a0f741a68947190e16cc8d1846116e907c61358b00805f16646f085910afa0bec0f88afb15d62be45808aff15d20f743dd83091cf61e0c01741f18afa16642c88de105f61b9c5ca8b2d16c62d4c58b80e103e20f6410d8dbf12820d320f8c5991bc215f42c882fb0dce2df45b18b53165a038458b804917c6353c2d8865f146e2e3c5ce8b950f762b8453588bd118a27940f8886b144a1e548df41f19bc22e745708aa9080210242058f3103e1353e5ca8309171e2e743dd8ae115522df453589a1134e31cc4fa8ca3211a21ac80a87fd1b7e1a7420488c90aca3d025f1cfd10cc62f8c47341f19bc216442cc859d0b364774415857d095e17fc09281f128e100be2cc859d0b364774415802e8dcf16648ee81f30b2216742cd882b0dce38c45af8b6516ba353c5844e318b3216448ee81f30dce16742cd882b0afa305c33093d116f22dfc5868d4f8f7646f43c1802f854a482c3bd92a5011614143f682f9005e17fa60bc0e11a9e3532373cab91502290c5938b2916462c7c58e8b2f16063f4c33083090a4e3f744d08e3b18e6285480a886b22ee54ea293c78d07be44ea17dd429289e0bec293944d142a283c71d8c731aae2cbc58d8fd310ad07c601a825d10620dbc0f8916b053e442a259d0f9078507c60f882fb95d62c04103c20315d907c6a2794290a4e513450a8a0f128631cc0f88c1d0426081c6da82fb165e532c58d41f19a024a6425994a71c61069e306859b10760e1c71e8c170bfe04940d3885d00061644306883b070e20dc2cd8e3d0bfe049460b81a710ba1d4401a859923ba20ac0f8807504863c246014691965a2c5c51b8b8683e307c440986e70aee1a4242ed2fd253607c20d3c60d1bc216442cc882b034e1b7c37185610ae2152c2a8951d26de21741de94291d96513c3308af50a4f198452b8a95159a2c8c5bf8da3166d069e30688371bc216442cc882b034e07c437385710a4e1da40658690834f197434581a7034206b437390f1077a15842b8854b1d9750a4a268a1713ea1de43c1913329aa39dc4d287bb163138f6257854d01323eba6f0c88b1c79305e2ff836f10750c6636192a685f70bec10882c30631300e8ee931f24d926e63f287e70069223e9f884ab1aed21de8ee874d1d96305a43ac0031122395c42e81a50f5f4e2c37146ab8b62321c49240cb8f5e032c99880cb101237d4418908323ba36ca065c8090e7e181c2c8882d019647d407e8ea505821aaa065c73f08e24f840658333200d1ebe3ac88088daf084c7df46a585e240849998cf286d73c74001c88f06d633e48f7888f06d63df400187af0dae1d743a2875f10ea519c303859113710dae8f7836b00061ebc7c786d70e8a1d7c43a888f10ee2d6c5ac8b5d0dd6519c5ab86a5285e492c5b2493d863a24f243bc88f28391f762478de11aa11c0e3818ae889672e0443b8b4c8007000c36b888f0fba12cc8538c030e3512ce001888f0fba3e121b5c6d70e8a1d743d7875f10ea0daa001c6d70ebe1d74001874510ea1ebc8f7836b8f6251e2001c7b10b4a1ebc36b875d0ebe21d444780031efa0dac5928af723de038499494a7128e321c25985b086d7223c0018f7d0f5e1b5c3a2875f06d621de5938b11146e2be21b5c003111e1bac1b540038b4a1ebc7c786d70eba1d143af8875111e51f443b8b2f17122c645c88d0109e6087c3758002a8fb2dd45868b23146e304457a4877a3de1b5c3a287af0eba1d7c43a888f28fa1a5c60888770b4a35444d78ceb29022c9459c94a7863a10f23d7cf8f0f5e223c740882306d5523e5bb858116b952365ba858116b51ebe3d786070afa223c36b87450eba3cf467889b981fa20ec18693e08f5f223c3d78619104e15f47c786d70e8a1d7c43a948d0b0e2dd45868b2313722ddaa46c8270afa2da45858b6b13722c82a42cb730b0e2dfaa41cb0716163544588436b8c1a0daaa40c4b31b6d51fe5978b8916862c6431a8b90a8fb2da459a8b21161618d45b5547996962c745988b070c6a2d32a33cb5b16662c245ae8635163d4ca658d8b3314e32ce45388b048daf1e6436b5127880e2cda069c0d3012140fe59d8b311a922cca090cb43063a2cba020c121008137066e08b649e2f0e341af4c6396d61a5c5bb482198c62dd236bc88f10b2216c0d688370d1201ec16286d7104121d63a8888f119d1cae308874b094640fc2ae887485a31da416885ff0bfa1abc359882b23ba166c2ce803504be449c17c837c85a31dbc3b48b4b0e560b445c3889117122e0c39784ab1e2e3994994905d0d0a4aec2e693c9a792430a994ccf11bbe2c9459c903b063a257c4a1843c9e2f20ac2f892fd25364d0c0f8472b91161ac443c872b0bfd0b4657b8b830612044c5ba8b8905a22d6c3308f17265210041988e6b06fa477439785fca65319841848885164a497c1e2921123493c5e59c946726520f3490842d180920c245688a5b0e3216446108e650bfa1564397803505a251e43c1878d0f16275c59c9467079a10ac4af8d1b12863d5c61f89151e2e) (ReplayFast.packedGroup 6 0x101c59e833106ee3d6c0838b6d0d2e508a35bcb95172e00845af808d00022de43308d4d141e31cc19d813d201a21b45b6869310ba3d9a08bced900f50086310813d011a0e2441e8117173e1adc59480f906522fa42e98595004208cc5d087688d6f045c79e86210d6e1ad45b646b79e662e5c2ec833b022e2e7c3108389107a3cf49e6940f172a2de434b89eb144232545da87830d6e238c3ac8fbc93d74f345cb8389011a26c4a354117871230943108389107a27ac3858be916521d645cb8203022e2cf25f4c0f92889045e0468621071220f44f587070eb20cc408b88e293d74f341c48c25027a02343108389107a1da44f58b97172a41d45c18c7f16da377c5f44c7f823e4f825f4cbe90d261a5c6c94be9969e2e2c2478b3d080e4a145f4865d29ae2de25f4c5870dd6474c7928a23063627346a385eb18fe402a4f5cb97172a02345c58b830dd604f42be882b0b22165c2c985950b862db45bc847d00422e8434b80771dc6094c5948d7f1e46046c5df817f0b1d1ade09e808d15861da41c489c911162e5c5ca8621169e2e2ca078b9f16f21ad45b6848f0d2e161c35b882b0b2a00840978253080235fc8e981071273412c51146b78b9a19749428ddf177d1ad62c893a31ecd13462c08b5e827b34fc2688b1313d602341c4923d0662045c09e8b2915860e2435a8b83043e02345f4893916f11ad67108415111621f443d86b70d6a48ba49ccb83043e0f740468b8b10862b645508a63172e50f48a0878311c624e42c091a50cc2285468a8943178247ac1908d5da2620d32471c331071202346fb88e297d30f74000940f019e1e0c8a042998c7218dc0c38439178504f604689eb108613447c78b6d071218a4692829916f2161c65b8d9b0236041c91e8b830662045c1d38b970d2e26c451189cd0bd612146d98be914f6008407a813d088a05fc26f91850ada41925f4ca231a8e2e2c6ae824506e62fa455b4d5d803e0cc45c58a231c6a0a944718d5d0421366e198838906f2483c102944501f200046cd4f8f86620e24314811f159e483c9a8923e89a313445cb8f3387123092268cb3d04062ca41c78629011a34942688b7905330a6400044d193d6210c91e8629167a080c5948d2509a22db41c78697250a19743308b5f01f2416c2eb84d91db1134659e820316520e3c4328629011a308c08f83291c220ddc9a8920f04ba394c90b85ff09a251526c9c09d16f127ae5ca88911e65045e00d8117241d238e04882a5254a1dec3f6923f2039023e9e783ef17ae396442c408d811a38ec4d08c73182249c45cb809516da1c640948ad91542189c4488b9511c62d7c9f28bf51b264f548fd8b131f1e023c5bc86970cc2474c20589ea9f1f38ec50a8b83005a0d444d588b3134231cc56c8aa114c62cf4a1c8407079a3bdc33486a1117a22fc464890505fe079c2174d9396be28549388b9716522ed41ee8783234a2de40478d9291c730444488b950c4e238c5948f8f1f5e2e0a471ccfd011a268446e9271172e02545b68c05071e2b8c07c805516f2401c0a8408d982249c45cb809516da238c5948c05071e189c44893d523162e545c18055211a2b8c07c8feb1bce2de41949445020e1b7488f821311a6175c1e287b9089e41d40468ecaa11b238c5948c05071e189c8c5805527aa2e0c6088891172a2d3c938809516da2d7c9f284611b0e16cc33080d516f2055404781ef20b5401e08385da9dcf0fd477348e391c62e0c7fdc73f15853ebe31083892089238e60888e316be3ebc7c7ccfd1626087c9388b9706763ef41ee8389066245043c18df71bbe165c0488261054a0dd4952923e91c70cec9388b97012a2db438c812915b22a842d28f8f08c22d3c9e68b9511c62de404793011f79238e1ee857f0d2e40348d2840b0812285450789cd17ea238a7c7c09516da15fc60885af1f1e3ebe4488b949f1f169419d9271172e19845bc8627011e344c7de4f418aaa3062762c6dd1bcd345668a834499db0acc1ee8ec4812b0e2408f8095105633b48ee4095871218547b38ba5012a35147a040958c2a2e942558f6703b64ad46098333066a0252096cde90c8e04b41b9936a9e834e742fb8e6a9e631d2c78ec4a3198e47743954eef84264322765cffb0e0938c63a683871c613a16146828b27fa0c441204cfd8c42344a395c72b19f938f63a683871d0a37540298e31a19234f416182409bc3188c0294d4f870e462a66ece3b0b652e861c68ba0953f06a4164835b07ed29c6448895893cf0a9441582110e124a924a0c837264e1da242ec02f23ba20ac42e83911a19217602a802f071200bc30a85910b3a4f1a373cbb707ba4e9450a469181c245ea2facb3314e22bb21eccaff16c61a445a9426b87864c141dd402f805e1abc35980350be616742cd922703e30be4601402f9bc24774017826103e20f641358edd247d0f663a291dd04c218344158e6b06ea17d409288311aee2174878855113cd09ae3a291dd04c2183441591cd04d620c41bc85f5024a35dc17c803484d721740e692fc83e300bc0d391dd04c218346f085910b32166c2be8c5f1012331c32387350bea1ee473584011bd24e4c17c81cd285207c457d8af115ea2bac5748661110907c6200942903e2340454f826b07ba3a1a135cb2926962c0ca668b2483e31004a1481f3183a4ea410987830f42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c63cb87a1224201a450e8a3f035632dc07787a30f0612c42c889eb0aa21822258d45f09621a5c679cb2304062cda304c01b0c321a1c2c890a919e6182499f93630346153437245518f2e1e848908069143a28fc0d58cb701de1e0c34984b1a88e12c42a5c8691dee50aa0d5c6190d0e0cc46ef8df70b22165c0488d3703561b842bd854b0aa230620d5c2a5066206ac0cf816b07761b1c9be8f408357177c0d58555247d34de0d2819b0b1d33ce2c886071d4a1c1c41e4a3f996e1e7c0348a1d01de44843cb8783147e2e3c5be94a12852377c54989ef18e645c44358b7108024db48ee4a3f996e01a407787970f0628fc5948b231fa62c0c58f923b237e285a51fccb700d21e5c3c18cf3247a34dc6cd8a3f15f635145bc4d9b96ee351457c4a3f80d244840c187970f06080c6cd87bb247a2ed41ee91bd142a283c73d8e79156a28fc53e8b0d15d238ec639866101c216d480a886b0a22102c55d4d9b8afa16046ef8b369a8b03848194d37996e1e5c3c18d3699e732dc3cb878319e634de5af8b5d22962c22679c79700aa32dc03480ef22421e0c69b8cf32476285450789cd18e635141018d7f0f76452c8b88b051616364e42e8dde9aff008457d4d4595f20e2431381ef1bb2054c8038b6a9a6f1e0c3cb8069196e03848198cf396f22c348a58b76996f1e7c0348a1d01de44840c187970f0632dc6e08b6516fe2e743308b2f173a211c50d88b3142e27d45cb8b9116322b9455689a507ba46f418488850a761efc60b93b5086532de65b870722421e0c3cf8b9d165e186475290db0d0e175c1ee80d515364e040904cb7965e1e7c5ce939b0c3206b235dc06916fe1e7c5ce87830eae32dc30e939b0d7532de91e8b01173a2d94330884707ba2fde7e18a1497db3b3c2228f6097cb286c06a88b320b2077c2194ba181aa041c0a84b9f9b2e3752543cb231b322cda360d23d0eae187423b8051222a1b0250ec88b128325044ddd125083a26ea077c32901dd27ae34390f2929708cc108494191161b5643e887b0fce3e12153cbf71bee0242077c0ef105a3e943d187a1070654249018e192022483c066905701223eb422582a708363e6ca3242a7854e00543f2878081df44843d086d50656481c7d683831aea54241af80ef20ad1b9637088330dc91b5636a912106523ffa36ac3290f3e01a489087a10f2e1e0c1c1950924060e0c89a85c70daa238e5ca8b9d16e22e3c5be886f16a51b567d283831072171c41e8627226a3a041098e1920ae483c077810706be0f144248a151a3627342d086d529062a1c58c46d58daa2c047388b548dab176c5b5914316d9196e7388b008b432de45868b7f15ea2cdc65e8b4884b340b412c459f96862d945808b2f01c23662278d0190d99131612d90190629097e6a2812f012109666ea809080d305b43cb8069172505c60b8809080d3005c0b68b8d02da01a459f80c302da2e6c3c1879f02da4d945cc420d845a52b200bc25909e214043b8820d002e16646ea4207840e2baa00bc01704be1682106c4f10ee214041068259003e05b43d18ef1018644843d0879f0f2e07ac35692cf0b324c74102859f183a1c4c39984c5098e1b822cfc7410af6196a278c2590f3e1e5c061816d0f463bc40349121028a13c42cf87811f821684354865703361cec2a6865b912e1b922d0c01f2639167e12c87e122ea005a278c2a119e5083612c87a31de244842c99497041a34dc197c65b002d08363d18ef10b26525c12c801f259e1dd43b8801704be08342e686032639083650e870d041a084212cc797018605b43d18ef100d20964048859f1b2253dc3f18db325e64fea12cc7a31de21684a4b912102e205b432c87710f2e01a40b88ef10b4219543568035018616844168259065e4fea0b6c7a31de201a4890879f02da006c00e85a102e21954a4b90f30d4e1ab4000873f1c123c1c4168a3d018a1b541fc81ae82db1e8c778816d0122167c6c8850329ee43cc000873f13ee33ca0b6c4f10f463bc403491210f42479c0b6922300021cfc106882d0ca2238c3f093450c8d13c63d18ef1224237542c9859900021cfc4a086570a021dc41d88e171e8613c43118205002e1c4c0f5829292831ab4354864b11c7005432dd31f19e513c600f825f17c906b635d8b2e80d301a489081730f463bc435686a9006a06b42818339230906b60d594050cb106ae2ef937d1831068619c882c80d344840b980690bbe163c0d686570a0248fa034d12102e6252c19c87a317da06840488069035616846dd41a197da5034280865b034205ec03d84f101210ce619b83388d9b1b3401a46b78c164d422d3c63d0a1a13b226ac823108e169c37e413d8f6611e434685308043189c26a889109aa0084046813d1bd632dc4a044d589aa222c65d44d5811a2e2c09e8b4f00422d7c0008b79172e238c4d88b6d0d6e2ca45ca811f1c2227ac3498f6709aa17fc8ee808b095e156c99749eb865202345c5813d169e00845af800116f22e5c4d88b6d159e38441c7866110da4a145108b3d192a104c8d292b5078a1abca0d93a11ecd26c634b8a4923a5238e35b8b29071e2e5c0108b5f011a00045bc8581027a2d3c5c58401080e329c59e8cf1020e047c5b6848f0d2e17ac1cd89b08d6f2e5c046802100022de45af8b950cc2160409e8d4d142a27341c486b70802) (q (ReplayFast.packedGroup 6 0x2cec30c8691167a222c5a187bb281e1c5459b821322fe288c4a18d4721c2262a35ac7af0c321f6c63f86b48fb70d640e1861901fa16442388f0686b3070c3d7888b168618643488b3d16760ca41ac8d251fb22cc49ff8b3710de501c59a47af8f5e25045a147af8386186441b93ff166e25fc5988f3d107633c459d8691167a21bc59a80fd08f211c438593e10f5e01ec2dd8371053603cc10846918ea230da2ddc12327c109fe0e18759088609fc079847109ee1c3a13fc1c30aa21c3c2dd882c838709fc445869103863e1443e87db10f11a46348827f17860dac4458619167235546788b1a97871a4413f888b1e792efe9e7933723d922263758ce523c63e844444a33891e161c4c289af0bce312c08594fe911333946758a0901ba426c5e146c5889e03f233cc5931f6a503c33894a484ff1a4430c827f166a2d0c3628b3b0d2222540018b411672291c55e8a8519e23cf490c8837163649dc5768b050eba2b9ca1e8b310f1e426450a8a230566353489c8e6308122ebc45f866714ee2cda13fc6c500062d0459d8b430d222ce45238abd150a181c13f8b37112a4bec6788f3d24322cc458d927715da2c1484c8ae7287a285451182b30f1e353480a840b08124c8213fc6910c0e1b14444850329b2440433c8f0304fe1f4490481251841222634885911e0d1b1659d8bbf16821a449e6836a8d23222400086c516862cec59b8b3316721bac3488b311f4a2cd43068a33177e2d044488e0b229e20ea519c4610b02000c44a8b4119e21984a268b1b231a2852348caed0b02188c5198003112a2d046788661289a1a4458d4a338c462d0c5768b39167a2efc3dd8b411d0622441db8b0524ee2c6c6b5851701c21e0c1e28859069a197486a4889911218543628b3b279a2d045df8895197522263628b43167600045998b3716722cd47d28b3107121b4c5df90568d8b1b14444862323b1222636a86c51672222c5208d5507062c6a362c001166e1b1444486d5168122265998581167249d4330903e8d8b2ce40008b371666000c5a0866111122cc42308581167635242d78783134223744b38a330f9e1a4c43d863722c613a49fb86c49f4b1a5c3758db7247219843dd8fa51681412e310883c984b2cec612904b20af4f345a0504b8506189c1c8904a984b0e44612504b9dd22efa816d33120332244744500b8af602642a793c29aab2cec59e86f516822efc3738b051aaa1d8c4458cbe9aab2cec37a8b41167a2edc50a8e35177e2cc46aa8b33070e476a114c21904520ac2803c2bf0ef51b2639f86c91df13ffe2a382d711913f3ea198362843b1e2410e8fa89f5f47747088f7f04ae42ea362c6c30d8a4b727d6c2371cad3c2e785823302052f2e4dd8bcb1cc7102c73149bb8f86548a3edc41d0fb64b72443d275108d002663c800923450d2619080db069108a6411882704511b5644389bb0da93e960018b3c88b33f2437f86fd04321162622cd89188a53ea0b4c69725090106020816901a53e6e30d85d1244a03b22a6c57b0a9a1abc6b34f7f8c1e3d9a7a0c2611e67040c4164f238dd61f7214cc02705310abe03282ae97c7037c5f14bed82062fb23fbc6eb0fed02de06180b6993f030c64f4f0781e620b263ad1dd18e93bc608190f29d6750cc97549eb820627aa5e4c82b179134e62cc8d3888cb0bb42324d0d86663432752d1dd291522ae455833892970cb44a54e0986524f8a5d1c59b1efd2d368ee8fce959f030c8a34a8b8662461250fc329159d165e3ef8778866b2e8c07941038b2a0cd2079c33302050246079809082df05bc048416982d202420bac1750121048e091809081db03b404840eb81d602420bdc17b012103160628090818f031c04843358b2e0242081c335012103360668090816302c4048401d803a040a0bfc01d02fd006e00d817e8303006c0c041278036049a406cb1115f22d346df8b8a8c2704cc6d945f3972a2c5c6df8b528bdf2bc457a91a515fd167615f877c863345ec8d2426b893e184c2ff4133a3ba20ac099837904160ddc9f8826b22424a92135c82b02660ddc2ce837923ba4fc42cd8eb30b2201dc135835d0bde1adc60e847b26361c54406831884d720ac099837923ba0ddc9f884150b3a166c759820b04c206a41b083f9108609aa2f7c8af10b909ae70492a4826717bc8ee8591023e420c50f85f3024a041c2cd859d105615f457e8b61165609ac0998b3e84d7030c20a8a8b04d504ce07080c316f60f1c18e90dd068e2e644a38c8711da16c4099865d03be221c3714a1f943e21720f8d1cd03e2107a73cc5ff0bfa1b143618c029c33077c3704e098f3e13dc5cc47af8d0e42a40d187ae99a303dc3438cd089ef01a43cf87970f0603bc0d585510d82382427b8b8f16fa2d8c5b88b9d29421a5c8b88a23139a53bc6a28b5289ef1d6456184f71a8b188c22144f78eb23a2422184f716be2d749e58b5889ef351427b8d7f16022bbc57c886f15e913de6a28e811cf2198470c8847165e285471d84f69cf32c8c1ee8bb513d2285270cc6610d2e40cc92a80e11fa621a26a2cb2116ce35145794e098356222c7444dbb98e645fa6cdc2131a291b060d586098c1a110a2a8cdf1035512c69ca81ac8357448451f868703561b042c88a6883571e5c3cf87a12242287451f8cb700d21e0c0d584b1171e5284a858def1525) (ReplayFast.packedGroup 6 0x29d41948cfd1e7a2fa488f805505923b6403d889127f117061c18bdf0c423cf407c85d70b82174a5efc61917bd30961c1832904c231fa5efc05d070633c45e18db30b830ca408185c106be35e442a822f25e92f0e1c1832923ea173465d81028227017432e8113166618645e1832907062f7c61285cd0bae040c07c8cbb9e8231fe1ba8c3f18af075c0934c25984a01740898b330c3230e459e8bc319e222445a08d250e7e2ce43c2874b16620ca46a78b05089e11f49fc8d75223e084c5768dbf19fe1c12612c113166648145e14bdf82262ccc92d8bc380ba044c59986191a9e2c1461c8b3d0cba2c6c5e18b4117be1b9c59a8b390b2248947834bc396362f0c089836b16652f7e0898b331682511c02e861918722c6c59e865d148e2af454286e716721cfc9128e8d16862f7c4dd8e63184a2cdc61ec59304b1309632e86670cca45c43dc87c11c2e2ebc13088bf05523bc25efc05d0e7e044c5998bc315da186461c8b3d0cba288c5128943274e2f2e4688b309787044c599805d0c3230e459e8cfd15864f34582873f16821b9c59c4b3b9dd6024252ec2050479222e6ee89d4841f1d2c2cc872a82270174089820f0c7f1d2c3118d24841f0174089820f0c1a197431f8b410cc22cdc2cc86a70bf212a4a198e28841f0174089865d041e47ec1c6874d268e189c367889100a62d049488661166e27fc6c887afa86620b2107cb31166a16949f4805d0226349c59e8b0506121ebc39f93d515da012446889a7041e16cc06a888b1b7e09cc1098245183a3b34389488b80ba349c59e8b050e7e4f5457688d1142e25840248309148e2af454289251a3631244f98f89097e158c2b284851e861ee41c18329213e0d7c448888b078a363c5a08b43085616b63c6953a841f01740898d27167a2c1439f93d515da234451288eb0092291c55e8a85089e16b4389870f026a084c3c18107021636fc68d909f194e27cc448888b0802550c5a08b4322da1f0c1078bae91a3012465188d11ea236fa3d7cb05166a16949f4805d0226349c59e8a47157a2a1459c84610f5e22444458b41168619ac334927508a21f6c5f889f5043a1bf4aa188bf117a1f0c5d78a390d42398c0868d9d144d21d61398ce1097d1f6e50b8a25005a2f2a3d7cb3908c201740898d27167a2c1418485a527d2044457680490f5e041c1c18329187e0914130827314f63ce448f47af82261f6c59a85a527d2118402e811115da01243c98d27167a291c55e8a85059a06543d789b310ea36fc48f8ce5043a389c3804875966a2af454290cd14991f6e32e866923da2d023d7c049194626246df8d6f1f121594526479382120364166c5b3249e04d2089c5a500ba2c6c08987450e7e1d343a58b3d16722c1416693e90bea1b9c82b42cd80ba044c3a5873f16721d1459e874d0cba18345828b1b0dce2d0444885171caa477c16688751775044e02e8793166a18344048ba31682198459b811300ba048c092826127311e4e3ed862715da1ebc2bf85a50f262d044488839070e2506448932726511e4e5768b1b00a62cc42bf805d148e2af454286610cd619a459b80c3168634e44a08a1505662ed452e953b118a2fd422889e513421e4c6554a5d976a1e0c154937704b1250658d805d128609fc457ceef1b691f6e3d78b311c162d043308669166e030c5a18ac31c162d042bf8b1b148e2af45428aed107a20dc1c3889504fe2cf450a82b308a241fca9d47af80ba188c7058b410cc22cdc0618b4303862cd43348b1b148e2af45428ac315da28f47418895167a09fc50a8a23056641fca9d83a78d3e30f213fcb1b1c76250c6558db5089e084c38992768387128c2cc86a70bf101760e1827f1666000459b83a70eae01743308b411122233a02ec1c3074e1d5c3118d2503860e9c31187571d1a2d0c59d87af0f760174576827f00022cdc5998a47157a2c6c07087db166a22bc4048b41070e511c6a68b0509922b2c7fb8a1514360c248de8409104a351c45990e90a4e1e2c76b87208fb735645ef917e80bb0e9c0e18c250fb6017458d47db874e070c3ab827f00020cec51f93a88f5f1ebc59e46ab912a29021d3cb3104fe000459b8b3303862cec3d78b3d074e19845a0902d11220e0c52e86aa874f1ebc59e8b3104fe000459b8b3303862cec3ed838312820e9c1e291a51682297444886ab968620ec437860d16690e9e3ed832907061ebc59e8b3104fe2ccc0008b370b02070c59d8d7506be36ac109823301aa2c1490786ab15da0e9c08f8b4310de2cd2355c6ab1b7d25061c187af167a2cc413f81c3142a346c5e18b4311160e9ca218aed1282376a5e1ca0f18e6285468d832907061ebc59e8b3104fe000459b81c316761eec8bf886b166a10043068ca7143e110c9268aed12832c1443ec2131b7d1f6e3d78b3d04fe2ccc0008b370b02070c59d8b1b205a2d04a238d4d142a283c50d8e3b18e622cc6ab8aed184a3044582805511160c245a1843322fe077c6ec8b348f5f09fc0008b371666070c00187511682198444a8c5f1586427c59a8aed16361ad69648d5884ff070c2a8827f06b31d5c465427f838618643488b3d0f5e2cec4458b4304fe2c142a88b310d6a2cd424783590fb63be44378b368fb7113c109870b15862bb40248c571b7d0d6635a8b3516620d6458d87af11222d04a2381c30aa2))) (q (q (ReplayFast.packedGroup 6 0x3541c38b390ed24aec25584a90e5e4bf401a80f30bee0df4200841100460b449e491f485a3197434286f705a245843c2846c9847164430690c488db36646c88b2e87ab1834678860d0b223bec13d805307aa4a3c2fe86af0d664e8c01a838306523494236876904c652cc1d9873a88db095c9b482eb050e08d4115807b08da048a1eac60d1a4a18342c8827b00a620c41ea93a30b9a4b9459c8ce918461da2674c32929263a3c12b82532325308e2c893c087ab09ec86186830a4a0f5435786b30bee485a168c2d1161d0f5630685911df630841ea914484f709ec3068ce9138e0154a2c8c229daf2e745c48b9109e62dfc3758eb18cc248b2674c27b18460e3c04a87691a1a3eba609c891003109ee5618eb10e9a0e443068deb10ba2ce408f88af1efe33a404586af04f600d41bd8c1322b13ac65618eb1012a1da2766c2031b213ac6561860d138e015442e8c111062047c674cce90bf53a8e33388c09d1b37f42eb4e858f7e3f6a1d9c2f90765397e4cd85689c7b2c4c31a8b8a9c5321e48848f849c4f20b453d8e47018e4d7c9064c89a8261c4a49ec6eb08c2322449e4def8cc232926eecdf5264d37663308fdc9b572bd40708b589b232c94594878522be286c4598395165236445814d9b9f7a008c432942929461e148af80231f7a080c5818a1b11663646a238e5e9ad71d346614d398662377c4eb810324160a94780923f006a4f4c7354d1d9b1e337e6f7917090ff349c1c3825b1d0917962c3869902161792004c6610011054602792590af2189443f84e7088203aca868150996703340638150967b1abc87a4b398d66486a59bc72505c21c820dcc40b03712cd61c0911c8aef48dc425452b80ee15dc29590de9667181c1c4838301f92cc6067940e963703b40a84b058d8644f2576c6671d61046625484ab02312a1625480f283831a840e040c98192074400d40c9819207440bf4a478c0612ac2fc4a3d917a02ac110870493fb14ac23e49419a3a1f148cc48cfa4ba0dd2457c60f17491bee3e28c6c8b831a74205886c84ff1bac6728c9512de332419e884882270f748d2405d8df6455a011c5c1115e2d04089827f0c9a49d44238a151286017401185f515da1d2c59986231d06349458d92771b6922be02e8023110f224451e45f5871229b213fc27f112209fc011805d0e96233a13fcb41004648f4576805d0e96170459981130c46349458d9447289a038450a8ff71c76250c41385b51ea236d2011c64d167a044c02e8b3104fe0254576860d1a9e2c14011873f101234945a088d1142e5132011cb310c9a2cf459c85c11666118402e827f0c1a353c5828887022648b45a088910a2e33c41e28b1b004617d22d6cea31c7913161c389fc84ff17045998b3127d2221c089805d098a304413f8b3908c2337c508831b0426213441685f50706391a13fc4c518222bb413f8b410b824fa4744944b128113162e08b3316624fa43268b3d022601744488b411c6e2ce439f8ac315da014c2d68387098916b64578b43166a17049f48b331662044c02e864d167a38dc59c873f24aa398c2288a47157a2a1458288d1134e285c659806b0b5a211a13fc5c116662cc459a93e90c9a2cf4089805d1c6e2ce439f8e89213e09fc50a944c915f49c402e488780ba221c9388b42910f20942e0811300ba221c59c873f115e35ac59b8d39166a20243068ba316823494a238c1d1b362c6a6b5c8af110e2ce402e873f19fd34e602e888716721cfc4578b310b822ccc5618aed1046193459e81130d2e40bc5a0925510d21ee47a18cc3090a2c142f088d1136533fe69c8bcb80d209643368710915f221c59c923d15da017439f88250b822ccc08986231c1634945a08b1b288e4c92443c64d167a017437a884d160a221c3a586231c1634945a086e71635221e2e08b331662118402e86f5109a208c32681130bea16bc71d8a15110e35045a045f58c9a170458d85f51ad63042426c74d1bca4c0456183330652014c718464d8c9a30e402e464d8c46189c0018b410b822ccc089805d15da014c693860d16362cd49f48d591356252432688af0be9193602e8d271636044c57685c11666183459a8d591c7628544d5894900062d04a238db5109a084c32645c180ba1704563c6191871170602e8cff0e7e170458d8113277a2d046a69447142a250c5638477274e0b2c9724ac79b222c1459e805d19fe1cfc9de8ac715da170458d8b41022635345e58a169b3b13849694d919ade017267fc05d19fe35be30c8d4e9aab38c40d38dd499ff170493b8ac7160a2c6c59c8aed00ba291c55e8a851aaa09146c8892719fe44b45a08d6f142a367479b90991661367644a8b3c9b23017413081030b82286c6b780030c3220b41b48d6b107535565638d5514360dac6b7c5c11636044c6a68b409aab170458d805d19fe35547b48b3c99ff249c5638aed00ba000c59e8dbf19fe2cc2563c5c100ba33f431083891e7a2b1c8228d6b96362ce459e8b05112235563738b4099ff224479b4ce1a5ca175a65dc7111e4208ec11989ea99670c24659891f123a328c64a8c7312c2211c4dd8cd5233e43a4a1f4cb380921cfc6df8da1042609143888e170f061ee465945c18b8232ec2e18db2997701745ef85c10c3231fe1c18d7906520d7c1648a7523f6411411f801f184a4e2423e4bdf8706) (ReplayFast.packedGroup 6 0x84c656468f823a2e241ac8b9d08fe18646788b2f18222c041ee865b16e620dc9ff8b7f18a232dc2688023118e05645aa8b1900922e44247801f0d1e38f40908b2f07ba2c645728a6f155a283414d871500f6113c0c184bf130a32546758f65289a3fc45da468f8c3201dc23c86831d19196e08e8b8908fe056430c883b0b22314459984710b3f37542dd447f823a2e241ac8b9d16ca3044580847f0c1a31440008b7f1b8219846788c17165d11fe0ac8c11023a2e241ac8b7316aa2d945808b1908da1cfc84f8e5111a22cbc7af89a7089e32aa236cb0116320a5c5b98b5516ca2e745c88001091e2dfc3308c17165e0e0c19490831bb6483c10981071b7e228c2f3435991223d546ee411d82b22d5458c811d173a224460992d700462cbc10f8a59128a328c6df93cd160104760ac8b550f0a1bd408e835916ca11b45b9929d0cc22dfc000847f0b3e16761c18329184a389a23fc7ef0dea210c0ac8b190f0a04741ac84f300462b5c1e69373165e3b2c3dc82131aea358ca22446d8fde056413d860d02b213cc01187ef16aa2c64580859f00920c248af93731a4a28543dc87691a36261c43a4359823a008c0ac87ef16321e1442186f50c320d64227907515ae0f349b98b2f1a4a0e0c1948ecb0f721da41098bdf18fe0d7407d93f907fa0afc901877c86b3503c30c811d004605643f78b5516321e1442186f515ae457c9b98b2f1a4a0e0c1948cf1142a285c3dc87691a3627d45ef865b134a2c045e1821300924b94341835d24061a3c968859c823b05643f78b550dea047437b835916e61aec23f88430dea503c236832b1de60a9c6fb807700ea0a943db8e3c88db210c37a846c8def210c0ac87ef0ed21bdc23686191a491bde5b28a2f1dad11fe0ac8b550fc20d645b9847f0d772d945178caf253911fe3dc87ef16321bdc597832b054e0a941848ded078a40b21acc6f50fde2d541208b65145e37041688b7e823b05645aa88430dea41d41ac8b65145e370476b905108fe2dfca588779088a19843f08cfb253a00d46808b73023a39921acc359054a19fe0818dde86b3056437a90750efe44a42ca8dde841f113c37a8b55054644343dc87e324fa2e420f0d45b0001056635d8895172e0d645c48891173a1e1458c84b514de05645f88ce5142e27c433f90e482b3083c5c883590d7622544488ad7165e2ab45378ae5163212d45c48b9d172e056419587850dd6188c6648a090dfa084c22781e110920f141ae8831071e47e492f897683c32c645cb8309173a1e145c88ae514de2ab450b8a1b13ea22cc7ec87ff0cfe1efc28885671332266c46488bf03c20f84219415986121e143758023079a457c9b99549142a285c50787bd1c6a27d46308cc914121bf43ff82170a22159c4cc899b1252232445f8295080a05641d046bb8d7648045974ef386560a9c7888bf71d73074c00d4bf786560a9c1528bd30b1d1aee10783591de61d7456b8c130c463f9c19d93cd06d6416a1acc7571de6083c3118891173a32dc1ac800116ca2dfc33087571a4a48f45978b0107ba2fdc6a6420f841e3ae4311874b1c162b5c35d507d8662217a35dc6230e961aea832c3c507d649846f6420f8c461d2c10786bb9a4a2cba107c6230e96382c5ce83dd247a1aec58091c906b21c447e1844f16ca084c50a8db5234a251c5bf8c87041e32ac5b94eb98c4630e271ec77b0efe155c28244d18662377c6fb810324160a9495285051dc640b200cc6ab1de61d5c3a5802309a2188c75c801889a32de45c18b2909a238f275cc7bb1d72101c42b820314522c0c4598f4aa0b73704a3f50578cc240fe34b84c899bf337c3fe4fe79fce0002816c3bb1fbb104c20880349fb715d401a4fd99b1e2e5a7d7c10b02122ec27d2cfa5256d3c9e79390409f4b18749d88477020608143894f698712412a62acc551b4120fe330883f0bb50e6e731839b19513d4620581e3272d3ce62428eac987b339463c93070e01071e08581c686cb0d941c18b28979319c40108c3d1bee140c5e492229e5352845c7401997163a0c58883091c1622441db8757164e2e0410f851700320f140118f0d23c93b4606a8ecd878a168a2d6c7cd0ef5131626285ac9d1f116c3804e4987c641f48704d3d90561732674c74f1a79177680d926486cb28740118b97070e080a072c0e5047617742e9835f08e250ca072c36101ca0d9234ac6950d3223324fbd17f1b9232c2491c74f1985217e4918a2e8fe727dc94b881a8b470ca42d1468f8f721fcc794873a81cb0394a1945f79cb20fcc3478e5918d208ec2fb83632866204623887148bef396411d868f18d2172c38a430d80f21ecc92942d18cc238da120c59104f618341ea82d104821b2c341868718424cfc42f90c10ba509061ea859104f647d48548241088211f403b8dfd29724f847329371102209041ea82d111222874186846d95ae2cba186d1f50882224450e846d061a50a2236c5910c1a3b42186cecd0045090613d83d5215247d483a82d111221644306928f0bfa11b435786b300ee01d401a87b708fa007c12085f7061a20f2611c1c50dce2c4256bcb9d17121bde5cb86e7163117de02988310bee095c1438a0505da1df2168c59105a24a3c35986af006a18347b6883b070e17de724876888db2b5c6fe8ea485a3183441d8f6d07aa164413d8a1d1846)) (q (ReplayFast.packedGroup 6 0x4044ff8a0d04620aac23a877b00f6194432287e3035e07ac36646bb91ea0b0400e86bb004650a4a27942504062c8c37bc66102d11aee160923d11ea1d5c00e8ddf0662365c2e18f610f0613dc890844f08d605bc05880cd15161b340d8841307860ef43b983c5034a3d0c0ee84850d263a0439586bb165a2c8459186611e4d1aee74086bb10d2274437b472b96c62d5c5ea88488def1bdc4248a15139a1cac5588af315f617ac3e088828e5738ec07089e91c0e16d237bcb7115fe248465546bb9446288464a88490bde2d8c4f48b708d1f01a49b084b08cdb3b0c5ab464d8eae06ac00085c38e221c3c506847508d638f2160c7570582136c2ddcfbf0f3e2834387939f0efd0b063ab82c11fbe0b043ab84cf9f7e1e7c155870f218e11d4235809b1d3638f2258c9ff105911fe10f83dd1a9a2b9c68a8a150f220c8418f89431aba47aa236c74b0b221caa22bc3c524bd0bee5aa8b731722123c61688dd1ae646bc2f342bd8fe61dea14bc23100f506b607c80e482b34e0c5ee411da34a3b448d1401d802e2e5c44a801d0c3233c40ac8b551632005c5cb801d112a2cbc08e81ad18222c020d6cb97158e2e445b9848f138a1d445c486eb043e000c5ce8ae514de2ab402483dd02aa113ca078b7f04160d1418f888913b206b2105c48f128a33ac60081ad966e28ca0aacce718d5047658c8b2f002e2e5c00e89c50ea22e2410f8003173a2b1c5c8861902b2164408e80fd089e31ac4ea89491506377c326411d802e2e5c44a8c10803b005c5cb8895003a33d408e80011b82005c5cb801d112a05643488c111a01047600b8b97003a02be44a8cf0803b2d9400b8b9700062e7444a815916aa2c64306862716e60a5c580801d172200045bf8661015e2cbc84f83830ea2376c5c484f304261bac50840af972e000c5ce8661091e01245728aad1ab2268463c8737185a28cc4128b36803b0564313860d002e2e5c44a87451a4e02bc5398e5104c20da45f6882c802f05645aa8b19023a2e241ac8b9d08fe007430686190c4e20cc36786d9105e0a5c5b28b0108da23444d38155002e420c387844f285a16bc3308b7f13fe194a0aacb73165e3944655844f1ebd007608e8b8906b22e740ac8b19003a007c0aa8b2f035a082c3c18cb70f421cfc23d8f5f237a1ee470b420b835a055400e801f0fde04745c4835902b2082c5178337054a482c3bd8e3d285a155c771932d1d521fb2105c1ad023a2e240ac820b0e7e133c996420b82aa04843f7811d17120d6401181ad16ca2e7459783dd163200740f9815915ca29bc5568b9100022dfc6e08661234a0bec4428ff70022285413d8403080a036c071821b1c7627345b98c4b08ad06b63f7811d17120d645ce847f02aa2cbc1ee8b19003a0c241378cb70416084c506820504120af409081ad19de20c470a42bd8412482c3bd85570fda0be475490f90bbd09be5978b890e7e12c4822420b803a007c08e8b891df21c5423c820b054a38f2105c11d17121c5423c847f0e2220c477c801d003e0ccc71e82a104160dd41bc81d7083d055600e847f023a2e241ac815916aa2c6400b8233065a1c4438a88311c560d7406a83c5035205542e180f91e9e2c0414d8049129609146d08925194623b44b08edf0802407c65341558e2a007c829942d24164fe200ec47f023a2e2400e801704de05545178ef913fe19b43d7426f82063b8465d8f4f106208ec072871508e202420aacb7f023a2e241ac801d163211fc1848b9d02b22d545b28dc10cc2349439f883102aa2c04024846d23ba33ec0118def1bb6370c50a415597221fbc08e8b8906b22e740ac8b5504f62dcc194848f241e041c2f389af18f232544bc8ecd1095005e08e8b8906b22e740ac8b5516321e0c65b9121002e1cfc9ea8ee116fe2c045b2866111a248a200ecb19061204745c48359173a056459783dd003a1e0c65b91210f461cfc4f58ecf1ec239ec2208e98803b11fc58c8309023a2e241ac8b9d0b7600741378155057a2dfc517868f2445055608e8b8906b211fc58c8309165e16ec00e826f02b22e741ee805502aa035434788851fee100418d84d11d4d1a3e51786711eba03b20aac3dd0612353450d88b30866077c1c4815484df2e7459783dd024209bc3888ef910622dfc15e8d4d17ca3fda15ec65d0cc22d94081847101da1742137c70b158500760ac811d171216ec1ac8b9d08fe2cbc1ee8b19061201547b08bdd0e2a20c403a82c9057a084c3478023024201b40088cef123e257432e840104de10cc12281df06ea055407989a900391a3e03a8c9f01a116ee08e8b8906b22e7423f8b2f07ba2c64184815916aa2c042dd8bdd0e2a0b2415e82131ce2247c6518ceb00da25841a2802308560c6c6a945bb960204745c48359173a2cbc1ee85bb0632040c32dc47103410c665b28a2f01c20c645bf45bb889e04745c48359173a2cbc1ee8159004604842dd8b65285a038488390d91fee2dcc5bf865d028916ee2278b1902b22d54024847f023a2e2423881ad0e7e4ffc4188b9101e616ec9078b73290a041c24790470bcd11fe08e8b8906b22e740ac8b5516322b945378aad08fe18646288b91196e196c5b9848f182233c441b8b01165e4ffc1ee804916fe13440118121118e1a3c08186bb089e12fc4c28c9519d63d94a268bb51ac23fc235dc7150b9a) (ReplayFast.packedGroup 6 0xa44628931039618c4488831d06760e544b781fb04ce4fea156c2ad0b4a32541e9884b1b12146c83f86f919d6319c01494c0855b152464a806d0fde36243c2907f07a6212c4a68c67055a2d9416e85ef0316446c0e581f7233624b22f7c029192a36243c283d31096146c83f86f9129a0c7445288c50f5e23dc488893112de08940e580bd0bdd0ab66338029192a0f4c37c894d19d60c7484088f11252072c15683468bdf07dca3d42ad992a02a41e9884b1b12253418e85a901b625bc0b381bd29f610942f782ac8a9332541e9806d0fde212c6c4851b20fe1be467591a50cce2d945278a8d11820b7450c83a3992a0f4c42586671b12146c37c894d063a21d44bc42db9ffa53ea0e5c3d3063a0e7c88d82db1ff901b664a83d303961cdc4258d890a36299c0618b7b0cce1be45c9907f117e25dc2028aa508062ebc29987d90f0a2e1446289310f062534675831d18620d1c0368ffd01aa11dc8638a0b074624845a885970f7218cc3178b6f0ac62e34843854892f31ebc4b74977992a072c39b80c31b122e4c3c28b850f062534a7d82910ef61dfc3f290c700d9248632e90a90fb1072e0e58c9507a6212c6c4851b0fde1be4675831d12de31641e88e4923a241220e5cc9507a6212c6c4851b0df22534675831d0396357c62c834707a20adc2d4900311822a3443a41cb992a0f4c425865d111a169449086b10c06229c37181cb257a42a2490cc9507a6212c6c4851b0df22534675831d1abe31641e882b7200623042c38a9110e9243e5ad866116e923d65528a67176121d6318858d03ee446a39bca1d0e6d1ebe15b890f03f51cde39b87a9076a32545c4801d1b121e144518b968e6f1cdc1da8c9507a628745bf91a516c91cde3d483b5192a030c39b87af10ea2e223d7c0c30e92007239bc3b50e6e33ac1e9831d0002164c3d74875976e2e5a417c21314311ea63d480c3076a00743ac8ceb1862084c03487108f531ea41da8c9507a628745bf91a50c322d923d4c3b50886287400e45ef8106059a1dac94d192a0c745da84071a9a1e0ca7d8425052220bc43a86f50bde16b41da8b5d00021bac3d48b58876b32541da831d0b26353432e8ceb07a61ebe30c8fe4876b32546a68bb50f06253420394fb052220bc43a85ad084a23d437a8ceb063a0cec1ca83b50f5e43b247ac82f11471d7c4e245ef99d632541e9831d0b4a352c8d285ef0b5a00022f7cceb192a0f4c42183b5050617ba43ac82f0fde32546a6894d080e10940c58bb50a360c7480986f919d63164824482f992a35344a68407084a062c5da851b29f60c7480986f919d60f4c1a38027016a231445e8911126223c44178889176e28640fb8875044922265af8d4b1afd21d66a6818b080e0cec1ca82671f7a40e47fe895b01061f0c63981670c5e350a417cc95176a353428d894d080e10940c5831d20261be41e98ceb29f60d1c01388c5122222f406a865d1c7e30c40fb82dd044a07ec3c28aa11ada2db237ccceb192a0f4c18e80a3014a1be45628add105e20fe50e8ae4905f101c6a6842f0cba256c6398dff1c7e2b248e9922315991ebe37587a98c6225ba37ccc950f5235320fdc6f903f51ea664a8661015a362403f807d00ae253467583d3063a101c1a394fb084a036c2d4816712de23dc61982ac80e70ca470880731eb51dde6fb80908e6f19c4061801d070e000464586d9269917164eb803481cb172c2e280e48ca301a477c463f8dde0c8c49944c9823e0df47358263099200d2285d4b30eee0dda264c60f23ba2ce20f8c60d112220ec4168f0706d24e320adc01f1c79052631f8101096a0074000834b029207c42648869144628845128d47192a25b44fa850b14d62aa45708b17170e2df45c78d110612363c32287fd0f0e1e2429b85671332266c46488bf0cc6056c626450b86a245dc3288ad116ea2e0452d9475291a198429387fd214218da264c34b1e521eeca4793d116ee297c56a8a9d17021e14285865083e30d2c00e800100422de45ca8661250a008c19581f10f72132492f83eb0706376c4aa8bd289930d2c0008b790b022e2c5c186eb172a007493483831b6620fc6cb93ae83e32e5400e928500462e2c5c1802110d2132451183c51a8e168c92f8ab7048a43420a4c1010696007400086230d2605245508a6315b22c4c5c18d7f16f22e545c5943d0dd61a5c34e869b0cc21ea44d185090c8a232445e845710ce07c2322d52f0f8e102491845098f1e48aca8f445783ca0f842bb41498d2604041a5801d0002188c25a872b1346052422b93d116222ddc52f8ad5153a2e0434e869b0f0a194450a8a17141e38ec4fa89671b1e26943e188c9175e26642b384630a124a7ca47864488af04041a5801d00021eec0e28b750cc207c6a5a802300020e0c5a68f8f15be117420084571d0d052631189a302022e3c1c18b4d0292008c7c780511bb62b7c4aa845d247e15b424f925f09be4a94296920682930e0c5c38395029212142fc85ff023e049456f81f108b91cae934882118c61a5c35dc1c516f919460e2878527a2211a326c8470a173d4c50789670c721e144238a0f18e6285471d886910da27443e081bd175e25c4322850b08b613b2322d22d0b6a02d47e441018eae23d40808f1d0c990b0664c923a820323d491e82c10eae1aec0008a2f00d22f2c1fc8ef92392)))) (q (q (q (ReplayFast.packedGroup 6 0xd8468d8a1d15ca1eec85989ef18e621ac200810f04e50d860988ad900fa01fc02c808100ae016c0fb8f6b014a029c1b042fb82622b6403e807f00b2020402b805b03ee3dac05280a705f60d864f987fd0f7620fa17dc07d00fe0164040805700b607dc7b582fb130e2b0447c813106c20bec13d436183ee0bec1b0898711d22b0419d80a315620e8c5628dad0d8a490a1d1c0e11a510d864c388e903ee028405192430c2a181c558923515890bee0988ad905f62b443ab836104260e8c4fc88b307ba42e21d1cad9014a029c6fc87fe86c304c456c82fb15a21d5c19d807d00fe0164040805700b607dc7b58267014a029c7d98d1b13e61ffc3fe87830f762b9406185c285f701f403f80590102015c02d81f71ed60294053821f0f0a332487587fe82630bec55c81f704ce04c485c93ef078a0f342008abd065635d422e820504ca026c177902c82630bec4af89871a3623a455c807d00fe0164040805700b607dc7b580a50142028c7d98273042609141948383187e0d8408380d502622ac43698e1123c10bee133833b07ba42e44af8d1b061e0f7485c895f1a36150c1098fb2854f11a42e6426d8e823cdc7d2880320dd07de56e826d1a4e2b640fb82fb15c20e8c85c93ef078a0f342008abd1d2a0ca415385a3158603fc667426d84da2b6455c82fb15c2029405183dd074610ca136c42504da3e34568426d95720bec57081f70686091413683dd1946258485c426d843e0294050826c884b099c506821305f62b8455c81f7014a028405183dd08662b744af895d1a36250c39b826d068a2af4122831b0e6a191c39c902d1cb612ca1e8c7970b590bee17d8ad103ee1e7c1e887b5084a395c69144259f7e10943da879f0e1e0aac267851f285a3964a9844258c8211321e8c26703ee0bec568879f0e1e3efc55c85bb141a18b476a877b0efe02b43e687e30a3e0b7401a8abd0cea1ab445592ad27b50bee56e8d4105f50e8e0fb80a50142257c4b08d1b13ea0e8a17dc1f705f62b6437a8267014a029c55c830f123e328c68d8ceb12c227cc52c90b90ffe42cc55e83c50f061ee4a0888610e661de45ec8520874742cc662827285f7000c56e42e78ef6206455782e706250b6e15f8e5683ef2b743a28ad900b2016c03e807f0102015c0fb92d504ce0b6c55c830f123e346c67589f305f62b8452c8c1315790b6e56e874b15821d1456c805900b601f403f808100ae07dc96a80a50142029c16d824504e6249468d8c4913e636b42308ac507463fa457043a391222efa16dcadd0e962b043a28ad90142029c16d89251a3631244f984c1090a1cec3dc90b285b72b743a58ac11f66084c16d43199122145a17dc0a5014e3fa216dc0a50142028c05383291aea11741c18c3f078a10040eb9379090a13044c688b3085108de254873b0bf24dfc2fe41f78e7e2b720e5c82d23ba11242568553142639020e1ca9522e22a420a2cb7d1d5a2dc2090d079048e34142a2849681df03bc3338665118903be425884707c21e3c46240b780f64b9466c401d816e188c090801d1f8e2e7407783dd16ca322c5bf91a5142a3f0c69a8b008243007499e80b681df007405b862319ae2cba05bc01d028a1d640e58895016e2cbc64780ef27aa1fd205bc145003a1d6405b8ac3160102de0a281c3173a0f7419d80b7003a1d641c3913516e62d9407083191686048486e8d99220e2dfc3c1844f265a00020e5c1451d1200720e1d019003906f64488838828b0074426814516e618340de8b970386072a0a2c0b7000237045bf8b8917221bac5aa84f316ca007424781f700062254141875f1c9a2e745808053165e19840a28cab142226841098c2d25860a2a0fbcb9116aa02dc5b280011b822dfc5c48b97038607dc5ce8c1325ae27245a18b2f1602083e070893c83ef19843c2927a838702dc0008b6511223b5a0b6c70f0e2211e4116823713d601ea05bc01d0c324cec0fb8891173a02dc0e18b9716aa00743ac874d171209045c8878516e652140b68b2f041e070c5cb8785003a2124a2883c51686445c1958df701223c5a107c1c3003a1d641208b7316aa02dc5cb81f711222e745c48785290a1d345c8816d165e1bac17d8a0e83ef18640e5c1451075070e30c81bd802600720b6c6eb091e00741338a6f155a22445ce827f176a0f744ec8a152a92341471a90fb17821bf4190845515b505161c3801c816f02dc5c4816d003a19c477c822d046e3bc205bd40f0b2619c430c86f520ea525ca6c9025028a00545b9820f0f06482c05b4167811e37ca041c60b038501b668f87ad25c100160368083000a33ac1e9831d068e319c58c83cf150600a40e586f9192a362484a884a800b099c0028ceb192a0f4c1e8884a810732546c483d31096146c63382b70052072c37c894d063a101ca7d842503ee062c46289e502ce25bc318808282cf0adc8fb40bd8c36183ca7a408398ce32546c482b707a6212c28d86f90052231449888a511ee253418e9009017a059c04181bd05b5001618e86f918ce00a464a83d31096362428d87af12de0adc4628931129a33ac1a385a920060e8c318800520110e8e6338c951b120adc1e9884b0a3600a437c83a31d45052e0a5814f0c4a0152156c12301a507ee3e8877a839733ac1e98a19055a253464a83d30e6e01b43f7907f1096362428d86f90cce) (ReplayFast.packedGroup 6 0x1d2c355888715422aa437383dd1a9a2a6432e93a6806f005c54e803714f23fec01d8037007229e201dc037279a29e201cca99096a0bb400b8a9d19fa015453e83d515521b9c5408ae31db23fac5ef811b01923c545fb4037943a2ab41768167152200dc01c803d00761a5c54a940f2446113c06a84bf131a23bc09a403b807a059c54880390bd226cc65183d505da005c54e803b006e18646a7854487ab0bb400b8a9d158e2a82176c167152200dc01e8a8d07aa0bb454c43d5802e2a741ea8ffb14f10f5625a812900a6059c5488a8d0afe005c54e83d515321cfc2628a811a4e0b1c5508a7d11a226cc85244c58afe00dc01c80e1026a239446e90a487ab059c5488a8d006e00f4176c461097e260c46e82ec82cf005c54e803b006e00f40b38a9907aa3e9c54484c514fa15245468461097e26344938da118762a822a4c017153a0f547d381670c0e33d412044c58a92005c54e83d510ee13122e1c0e120d5152600b809515390f560b38a99002e2a7401d8037007a2254448860d15422aa42d48a7d0dce1524540874b07aa2a24546846118aa12fa2d4c0171a9e2a722a4c167153210e63738d251501059e00b8a9d0e7e059c78e838310ba10e44198b3917463dbc0968fb701e61cd478a837c8873005c54e860d18a1059e00b8a9d0c1a411200bc01715222a9421c8719007600f40b386eb15321b042a487270f7216a455687bb154216ee3a88c5e8b5321ec43c92b91609059e01d80372a4e27844938549153216a40b395270a922a644ef8c49154a10e400b8a91070e3a5c544801715222a9421c8037007a16ea2d4d5270a922a644ef8c49002e2a445528439006e00f454085a91da60e3454485bb99363f3454645a9954a2a04a938549153227646728439002e2a4438c838319e216a464d861104262a346148a888a932784493801715222a9421c8719007600dc2a48a81288629f413882130b5337441c18c9b1bb515264f089df11da15245468aa50872005c548803700723df451d8a788a93249c5528439002e2a4401d80371eda1d443ac8aa10a8b368453e45218d5e3dfa279c3851a1910e621c8aa4899f11c4079443988722a6450e8aad112a2a840e28891155112f65e982a5292112ee60587268873109421c8a7d007600dc01e889515421eec39389e1124e368221cc0170c122a42007c239001e1c5a214c89509ee25cc40b8571218e1de200bc439152a161c00b8719007600dc01c803d154a10a42f589b313123004682872715321ee427b870f089e287455687bb1542225440b85610af212f454444b3927245fa21ccaa501862ab400b8719007600dc01e80010b261864a078671089e10e455087bb0e4e277c624844d1552071454c8ff3097e2a22226c0010c3222447f34439938a000200bc719007600f4552801715321bac68289d913be33944b482ed151a10e454a8d9f281d10e6552803d0076005c54c8d0513be25a401c85870bd610a634b8425943a007200bcaa50ea22a843ac803b007200f450e80170f761c9c4ef896905da2a349ff8a950b0e1a5c2f542ed8bb2473a0b3d0b514f904e621c8f18821f1d1c69682eb193902b68e6841f05f21a92053c32904b64dd41bf925c814b0a9414e817502d613e403d40a3813240b2050cb7900062dea040d2d1151d01fe6388b7080fb1ccca619333151d016e5538bb7121d016600e929906ce46b202bc05900ae016c03e807f0102043c55a8add05da3dac09c8ae1014a2b3405680010c3202845608763211210a422640a1814a2b3456e82ed0002503c227922301aa059c2598ac900fa01fc02c808100ae016c7b580a10146029c24784250975029609c8ae100fa01fc02c808100ae016c1768f6b09662b2456e810f156a28745728697014a18643118ac5158219844378db715b22b4444a8e88885330dc56e40a595ba2874572842915ba043c55a875f014910a656e8a1d15ca04e4570807d00fe0164040805700b60bb47b5810f156a0e1c221884125aa2254214416782722b8403e807f00b2020402b805b05da3dac56e810f156a2ac41c8816715ca189c1418ad9038a3ba45684167943a2b7209ccadd099e2b3409c889102cd133e56e883f15ba000c052cad909662b2403e807f00b2020402b805b05da3dac05280a71c1d04e656e81391a822ae209ccac502720384267413995ba000c56c8139099f2ac49e68adc82732b741768001159a12cc564807d00fe0164040805700b63dac05080a30272239450e8c7322fe2b92259cadd021e2ad41c384b315ba01f403f80590102015c02d82ed1ed6043c55a8a1d112222543068ae515c22b6477481c525a912ce7558adc889b4b54214c1c515b10bb60878ab515ba1d341c38d4f04b64d343138623112a014c6c1831505da35aa212cf7702710e8e2fb85d508f211c48888fce86c305bc03d430f893e49342fc822b23b90bee1bf82fa83ef09cc0fb42fb8eb6193a139cd950456040a0fbc0f91b2a08d49ad413181e611a469e410f95ba20fc0878ae100062b640fb807d00fe0164040805700b63dac3dd813121662b444f78c7310ae29c455e413180fa01fc02c808100ae016c0fb8f6b021e2b840018ad90f7642cc4f78c7313e6351c68d82670dea32c4122830f21de1172087c2fb157204c456c807d00fe0164040805700b607dc7b580a50142)) (q (ReplayFast.packedGroup 6 0x346c62489f3204e3e2424285631e861ee4435830510e9152639f821b112a0b941548b7d10ca1524388906f1976084c26885a08a931e0c30c90450e7e0b94586821b112a2de402882a916fa0e0c59183dd176a285450d8943116640ec0118ddf146611dc9d386db09cd06ae0d584d085cb35141728b23047215240298543051f08e43ac838d05160a3c17490af1ae915261728b2306b3189c63742e585ca189c4e342e59be22d646a28b490eb20aa45be821b14ae2bd40298dab112a0e1c5bc913516ce3a0444d887b06362094011813b24c60c545bb82450f76123c88c8d171cc10aa6448821b9d12086c1ac8b7c84373a2450e801d05520b9410d8f7d0c1a33c40178ddf19e5086e74482a9143a0b9410d8329070633c453981110c32420c6ed9011241e084c96285a1064f03340d0421b9d12287415482e516922d9c00e8b0d16f2210c52b8b2319e60cc410d8bb520fe1e0c3c5882d09a215f46cb8b5908a22fb4608887510ee1cfc57a8dab118238ec6a38b7719560e6c229804484372d9c5078c731cc626ec50a8d471286346c59183dd0612295c19380891236086c79e8af50092426c6d08f570a921eec750421b96ce283c6398e6313760c9c3198a1b1166285468d8e3b0612295c5ac8e8100d6304457a8dbf21d2086c2d442a9943a00747448b0d14ae1d44795909f15ea2c8c1ee86ab1422317c5a48b591d022d9c024887b00460aa450a8e3b11d2250c655806b1fa2426c6da845311d90aa65ac8b23176a35341a8851b0fde1bd452b86950a860aa48a8823c85cb25fc080420183fe0804172414d8c823194126411583da04540a64aa59d8a487a550c5f315fd1dde7758776898b186405743338666131254ed1f3194d167e08186070b3e110c54e84711b6603f254ec0f30246483a54cc477222a4b4a26cc32b054a3cca1c7c621071e06b208bc38f209611cc26c8116952b525420f459f8b3e11c4599459f8b22167c5994a91827e175a546c1030ba92a263dd8d1c95071b0c87a4a819f0a220253ec59120c529e6115944894e30ca459a49578716255a537c41523962fca532c0910ba106b607c81ad1c56040a52dcdb3184a040a526c7e10f012146428946d177528f6718933d00a528ee51993b69473175c2e98e592a8e040a139c82b04e528ce081859104fb098413e4a118c321a421b8c0f306e2034a505c07523020b0c60f426f8bae4ec42c98b7d1f4a1ee4415846d16e2232c5ca8b2d0dea44843ef826f035206748b883c11452518c8488b408e37106c38d442396a62dc4976898b0846409a4fcc0fb2a8a01ea4f6d323020527ae31990bc93d303dc0d745b98c3e175a1d5c1d3033e0eac2dc465b8b26196a4efc37906ee09144ef49e58f7e35924f0cb210b0e2c8a4efc40125c5272694e8b80938b19342d449bf88c230a437e82b711791a0652b868116e926a64ba8e00931b18cc2d4498796422c8c5558b1c92f32c2c5868b11162621bc5834977962207145874975a4d21a5c3958b7881df2e3c03f8f2925da371c688405780ae03ba47ac05711e91ebe02b87ae8d2b015c8244017802e015c34a4009802e015c004420b80ae005c105493d802e015c7d7493980ae28f2493c01700ae461a23fc057002e11fa490c01700ae3a123edc01700ae1f6a22cc057002e1162487c057002e3ffa14cc01700ae0a6247cc057002e33b2157c057055d23be00b8057238102ae02b80aa91db015c00b8fee91cb005c02b8da8919b005c02b89ec9193005c02b8dd8918b005c02b91f0808b015c00b80448f97015c00b87ca9187005c02b912e9183005c02b8f9e917f005c02b92e8826f005c02b81368367005c02b81b2917b015ca4c48ab802e2ee2452c0171971220e02b88828e53005c02b87289143015c9dc489d80ae36c244dc01700ae26fa21bc057002e10da44cc01700ae2aea43dc01700ae368a340c0570d0121e602b801714c919be02b866e90ef005c02b953c8d47015c00b86a290eb005c02b953a907f015c00b94fe9073015c00b8d689067005c02b8f3a8567015c00b82b29033005c51c43e780ae0f9a401c01700ae3c6a2c6c0170b19162602b80170b111fd600b805714991f6600b805712e91f3e00b8cd28f6b005c02b90988f5b015c889471780ae439a37cc0171f891b4e00b8f708d8b005c7e446c180ae400a352c0171139193e00b88a08c9b005c44d4647802e015c5d74641802e015c466463380ae005c4644427802e015c2134631802e015c4614089802e015c044462f80ae2292304c0571189019e02b80668bdf015c46045e980ae22fa2d4c0571179152602b8f628a8b005c44c4523891e3032006c017001913c640e90550625072631281c8898b0de462b8374897f1f3c7144439a5ca42a21eacc3f08ba304462b42ed8f02155429141c38e9e13c20b3cedd1c1900f606485fc80772de43308b5e8073015c00b86610b021e1432640378d5e1acc01a4017954a005c54e803715121d2c3118e0b155200ec5638aa100722a642d4843914f900e600b8a9d006e2a2401d8a1d155a00e4639874b02ce42247d287b9038500ee0b3803911ba473c5464039941e005c54e803715121d2c01c8a1d0c46382c6928d4f15522a043558101176a2a843c28a988073005c54e803715121d2c99e861d1a4a2a0401b8a89002e2a7453e893f141e) (ReplayFast.packedGroup 6 0xc645bc82c5098a2d62162c31916f2349c5bb88950d562d2416280bf16ea16946788329070618347408d0e86330b140518023003a06f458680bf16ea449c18c8b7d069f0f341ac42c5878a028c0de80bf072e0fe41c882c508ba0b241a74397814600748938023037a2c3405f8b7501422244184842b12be250c52c92d716450e4605191cd078a06f405f83f927f20ca41c182c512aa2a7c1648a7b069e007c61f850507660e4444a8cf10c1a0f521c8c0bf0f6e1df2162c01d16fa028c89381bd161a02fc5ba81d106b22de20e8c383112a349c26281111bb5028e0de8b0d017e2dd46098b7d01462c8c0e886e716f222545738783058a104c20887d1006a15c41cb84f0858b304c5be80bf16ea028c59181bd161a1b9c5bc8ae70f06225419881d11dc60b14212839100f60a7487b8bd302b603243e991b88723304c5be801d037a2c3405f8b7501462c8c3738b79112a2b9c3c181d1058a10945bb86450f1e1e443558b49043e295c0c1819f0bd2177c54582651d920e2457a80490f6a257c50a8f511a9a191c360848d08c20552162c331058a4c641ff819f151507461c88895037a2c3405f8b7501462c8c10f8c1316fa295c35583dd16922b9c3c181d10802104c20887d1006a15c440e82fd0856257c60887b515e9074619888951d2a0eec1de829d05463874212826506fa07443e88bcd006910963a293f28723028c5918c1316fa06f458680bf16ea1b9c5bc40a38706028a1acc7852389028e05f81bd06562dd46098b7d161a0d6430c883b112a2de43c2830909b20e341af92b1014646da1c6c3c507d6498473d4359817e06f41958c1316fa2c345ba828f078a0fac1ac8a7b1dd60a946cb8bd30c1a1ee441d8895299a2de21acc0bf037a0a3c1f583c5182603541ad8359241a391c0d0435996b202fc5ba8b7d037a044444a8b79029209ec3c28b491d0221242308cdd14290a3e195835f06ba255495880a301fe067400d817f01d509263e08646837b0a3c3a68249070e06f2147c2490142210c1c68b59017e2ddc1ac8a1d1c16188c306801d051e2d221accb7706b20924448941686b31d8c5a482490142210c1c68b59017e2874306801d051f2d9c3dd868084932df405f8b7506b22de43c2838d049228741c88b77003a2d64335866914ae1094591828f23f618343118b671d022d2402984510fb62fc47778fa8884b0e445bb874d210a0d645bc80bf16ea2df41c68249143a2edc50d88b3141e31cc50a89431c760f7419d878507222ddc00e8b590cd62bd46d5909b1b6a3d4454387d9136a32ac4dd8401124d0d661c88b770e9a02fc14183590c1a188c029887e86b30d641c8ca1d003a2df405f8b75038a2de43af889507222d9c3068a7e8723287400e8b7d017e2dd40e28b79112a1d7c1c88cbf16910e461c68b590afe092450e801d16fa02fc5ba81c516f20a0c57a88950ebe35f459180e10dd619a452b8461230632ac7eb8791071f38ec43b41a7834e375451e438d817e2dd450e8619003a0e3444a889116f22df40e283599a9e2dda124c24916b20d641c6c619282d0d6644a835911222df21acc24916b20d646b78b7686b32de405f8b75038a1092172c3e10bd109261248af50c4e0b944488dea85cb092457a828316f2287400e8627072202fc5ba8b7d038a462c5bb428f85062de450e801d0c4e02fc5ba811123f6224435d8b7684930924591838d051e2df444891ba851f0924591828f116a2d22147c24916460a3c5bc88951c990a3e14780bf16ea183494e8b66851f092459180bf16ea32448fd8b7918ba2dda124c0e1017e2dd41248b491c4626ac4a492c916fa304c18c8023078a378a124ce331f8e2df210dd08326b106ce147835900a502fe212821b017e22545bc40bf817e15243dd85a0817f1fbc2a4838f1a8e20c45bb923d07122d2413d8b67091e1c9c12280bf08023b2489340bf85522df41728b0d06121fbc4188b77071e351c2a4923d169209ec5b3898b0a4e123c3938249048a20944118ea120f204a452b886b144a28a44fa88b30ffa363c8c8842b0862063c28a856316460f140d985a9187e168c326810701aa02fa418cffb0a910e3e15482e5161a0c242a48b7d13e6285451187fd1b1e0c1428a838f0b433fec5bb438f8a920b941548b7d14ae1c6442b886b1152008c43a8b59071e06aa2a4c2e5161a0aa45be821b14ae2bd444a8b79061215245bb87bb0b4226ec43588691062328c68d896113e643a46c787fd060a1e2c2f487ce90632bd41728b0d0436219402885490db62d24024889516f22ddc3dd82a90b4221ac200885700462df46df8da10426091422e8ec9164620c46fc91bc8db7225408087570c3a11dc54c84e70db647d22d0c21b10ca0aa41728b0d15ea22545bc854916ee1eec1848b7d14ae288c5128a291a36351c4fa88b320f2363c3fe830521d21e0c3c585a90c1224442d0833b1ea24644679840909a218cc08085631691168610d889516f21bd45918227070636fc2e38b488a93086c43282a9112a2de42a48b5916fa1cfc1728b0d15ea04045a488d1142e45dc02488eb1fa228944d98a570b421e0c5da884916460f7c69285a90c1a2d9c7408e63231e26ec31945a184362194154889516f215245ac8b7d0e7e0b945868af502022d244688a1722ee289452b932d0e22113c1098dbf124a))) (q (q (ReplayFast.packedGroup 6 0x16043758c3d135e2aac5b88a21065218346928c9104ee3ca48fe44c1943a10dc0508b9d16a603bc5b18b8f025a2e1c1c190430b021bac61e89af15562dc448f8ddb042618346788895154111b646e8c870bb62e842d94437825a2e1c50e80ef08be2c5c21b9461145e008c596831d00022d8c8218b9d28c60f1c52c91eb128a253c4af8bf1073a40ec77a8291172a1e0c2d6445f909a000221bc0ef000204b44268e2f01de00041948437184a12c221bca1d00aa0e0c19480ef000228bc31384b104c20dd4a2a80ac84db12149bc41e183c2079a0aaca1d01de2d8c0968b87171e000437580a10b023e42077c12d170e09b45c786eb143a033c3f780ef15fe2e745358895098a290490c8b2d28c22d4c58b8049086e2dc49768155089e115422f940f014201fc2c385891b5e384c4c1831f06421f1426086a51cbd10de067889524322c5c0968b8704da29042629461165a18640778b8f0b2203f42278c6b13aa252452c8ddf168109b656380ce822f1e0c69c40cf825a033c08b846d048107863188908822f045c06780ef14b6078208bc6191a9e033e067812d143a09b425a811684db09b458b8a1d025a2e1c5ce8b8f019e191405086eb1e5203bc57f8a6b0a92341c83c843716e24f14750893d11a515265ce8b8f0c8a2e541848f291802351c51289f3202a17046c787fd0c661e1c85e44378b2228745ce812d235a1874077826d162e2e5418480511e5212146b3869310d228944fa87fd0ac23bb47834423831e0b562b38067133d09b699e80cf025a287408bc24111c5033e50e8b9d025a033c8d6933d281e11a49118593167630bca1440cf825a2e1c5c786eb143a3ca40778aff096a0904a0792ed089e108c58b8dbd281e18643c180cf18ee29da077c12d170e045c67e8b8f0dd628746c2875f1e5234fc5a98b9d04f62dc40778e03281e0b544ec41179e7a045c1e18331185e09b21e1ca1d112a50a2136c12d170e045ca308b2d04da3cf41c48f690c4216941e185911ece2e9408f8f5b0ab20de4214c1db19ed0f0e50e80a1171e2c5c0968b71078622543b443c3825a2e1c50e8b9d14d612d43ae8b9522fe10dc511411784da2e3c50e83890c4204b45ce8ae3065203e45f480a114f608bc1028e11187e11745b8807f020e10042c39309144627342f592ed022e3382136cf3d07123da4310812d0e961d1402a81e115c60ca45ef80f917d23fac76c8de7154a29ec4aa80c90dba16541e185d7247e44a495241e1825a28745ce8d9b066234e4977906d1e66217c15280d0825b07842148619208a1cfc096826d0a9228cc6928e5106d220b22a4c1e1085218641c390448853078439f826d085228bc67f442984da2d4c0968b7116c628745ce807f085215249848a23139a41042428a25172a078439f8ac31a562bfc4688b168a9310a45ca826d16a604b45b88b6303c21cfc50e8b9d0802518c4da907d15862c5c050807f15fe23444d98a2504de4102214c26d025a2dc40f0873f143a2e746938ccb08521004a3189b520fa394405082611ebe3b3c2278441097652a2214c1e11996349c44a826d025a287439f8b9d1d1239441308f5f1d9e113c22094a91e862afc4d041e184da04b450e84290a92284430c8443285207844714549943a2e74214946304da04b45c78b7116a62d8c00089b1014110a60968a1d0a922e7403f84288a9330bc000442986621524511882d143a2e74096826d0ac6000443488e30f721d442144563825a09b450e8a110b26238a2a4cb8f025a2dc41368b53139a37ec6a844bb9e862684166c7b918e645c2137d45722e104b62dd826f172a09b45a9827b0c1a2bfc166873f08862c5c46888eb1a4a2bfc1368b530c1a1cfc5d18c1d08862c5c0248b63165a00bc76780e116720824102812d270d0b36306844304de2d8c50e8001014216041368b53171e3ca413d8aff0dea2e7458b8049059a0cec5f1856310d615241c18401090a376c22e8213048a12ec2f94563962e2e541848a6b1446289468d8d4713ea2a8483c8a930ffa0adc28a92a90bdd15263068a1d1e5209bc136827b173a21a41c18693210647742fc42cd84de2d8c136827b15fe2cb40708b1716a601242b18107026a23ac3068a1d000202842c0802f059a15222b1c26d04de2d8c306827b15fe2d4c50e80010142160458b8049005e2cb407082cd1e522e742fd86930a922894434454984da09ec1378ca3147e1c541098aa089e331ec2d942cd889e0b3408390050bf509be137873f04da09ec2cf85911ba909be2c88dd51eda181c13786cb1c7e4894272c0c51e6509be6298c21070e0e0c85881228107020c000426d89ca1d5c2e3838707062c5c278861d04da11dc165871325ca283413744f18b8e0e1c50e86ab020113963ab8a1d0b8e188c1c393410db620da271c20504c9135e20a8f10865b0cb45d3442588c2320c7d443ff833e0322163c2390e9a31dc163871309ae06ca1d9c0db01c627121cbca8b00690e4627d934486330914083911882b71a3472c867b0536056a162c3852a1a0de2161c4a10ade1392146c04f070a0b1403d84e308d20a2c129950d16350a2e14582c305190b16239856b09cd05463b08150821f1d1c3ea810f103d02fe52d876881472874050c0a3004600740de8b0d017e2dd452b831901422df489382c51646087c18e88f8858b) (ReplayFast.packedGroup 6 0x61e38d888f095647749d6860081df2c740708aee80d301a400040b5816a061c0b240cb85de099205cd13f08b901a651780690d91020e46681368033288c5128e3b1a8e27d483c83051191000e03f8019279a02e404180ef06d6000a050ca510a4a402a001c89100064b5c58e4003943a00740118407279a22446a08a4315d62c7c0658b2503e22c842bf839b08a2000c050869723a608045118a291c7622cc28b821d078a226421540039122000c33a844d12ca477c72a8bbb033e069410790cf13fe1aa4356864b065d083e32c850304b107c6448860d10760e1c448860d10764f34017880900061da459c882d03e20da40b340cba79a350450e889109b60aa40658aeb003a008c2038b2110de474c7448b27144a2c0c39f88d081df020c03f889100064b5c5944083817201fc00c8083143a008c00180ef205e06f65f5801c81df287400e800317d64ef2041c0b900fe00649e680ef06d6287400e8023078e0c7419d93cd00a622441078b4b16b6270c675895d20762c3c04181bd1aaa1132107ca1d003a008c0018263067a083c4268202841f0f1c18e8a1d003a101c9e6844d01424b6c1db8b4715e6083c5b543b79e4a474c3758a2328ee2be219ec263143a00740018b4516ae080c4268a1d003a11345ae886f0141098e50e801d078e0c7419d84071122183441d8263070e53cc4de8b0884c72244306883b279a0c7413183870879098e448860d10764f3450e801d078e101c4a38ceb190e257481d842d03be428c0508581070e04b63818b0681df02e401183c7063a01fc00c93cd1122000c5c18d7f169e0dac5af888908c225148838bf116da170c3069417162502e6609807e81070e1c9a6883b170221bc699401980fe4f3403f8623076e382c3b18891110e113450e801d18260dac00c407f81721aac05c807f0c223a0c03f80b91e6203bc05c8a1d02922cb40968b8728c22e5458b8b6300fe020c0508581096a2e745358b8f1e52051467282b11f3a4afc84e845b076623920a2c6eb13b227c451089412a5e21a434e86331b1e0c244cc89ce80ff03bc03f8a1d173a02e40968a2f08be05246cd4081935e273463c8a231b0e16c422d88c480ff28745ce807f16e2051450e80a1173a02e4077812d1dee45c44368b410f723ca42009301066232843a581491d324a3424e808114963b8c0aac175077905165b88b95143a2e745118a25139a27d40a281550f82125429b8b8f04c622c458b4263a60202e20aac12d170e03bc5b18b71143a02845118e3b043a514c5ce807f040227340a28485144a27d471a8b95017212d453581550bd21e241838263171e1d2c19e849912f6266474c85670ff50cf671a80ef16c604b419e8b8682ab04b45c380ef16c62dc450e80a1144638ec10e9453173a01fc10089cd028a28944fa8e35172a02e425a897d02aa1e241318499067b116c37686fc84c72e545ce8a6b29420abc4fb421d88c6197c6c34201944225b45118e3b0cc616c40c3863882ab25f45b88a1d01422e7451189cd0bb6041c0a28a291166289403f80ef28a62e545b1812d170e29ac100815515fd08062d48e3b0736042444c864710321f0c204893b0402230c2d9812b0861055671a8a1d01de514c05c84b516c604b45c383890c5205545c784991a9e301422d86ed28c21c020aacb9d0dd6528449d831b13bd02e650e80ef16c604b45c38b9d14d62d4c8218437014216040aa81290712098c194833d162e01541ec8b950c4e09ec5b8807f08a211b410e80b90cbe198c2f485a90982288c5108e3b139a30f42d98ff9103113062e089d10c8d02e62c08d87134231cc46e89670b8227442ed86390172220a1ecc26302aa0f0e44a811084c70f0c1318b5301de2d8c1ec8b710786287421b80a10b0204b45ce8b95109a26a45c743d9878605545ff827a878713c41988b2d02aa04b45c3805528c20f6426083c31ef913c65968155071204b45c3833d00aa51841ec84c110ba185408f8f5b174a3d9c1bc9455251513065b88b5301de2d8c0aa8389143a10dc050812d20862e74313889508da21043a292a287b304b45c38b53162e01540aa838901de2d8c50e8437014216048218b9d14d62e5431383d9012a2dc4236909d0e023e8410e86ef07662952236c581139611b44e943d982aa04b4501433d82aa287421b80a116a603bc5b1812d170e2e7499a8b8f0dd6098c794899704f62dc2131c28302ab03bc5b18a1d086e02842c0812d20862d4c5c38b9d14d62bfc0298263165a0f6451b80e10b6626844d389ab185a2fc44598d55171e055495186eb06360c7c190821304420cf426082451962341439184890f8e1a94466893703c6102c42244c1870e0dd41438401196909de129930c84c72d4c0778b6315fe287421b80a10b0204b48218b8714d60ca41c182771a4e4cd45ca8b170092098c1098aa117c6247c6728c79187a3ea47d085b30dde02ac06c864c84c70ca413b9335162e04b450e80ef16a610dc050838316c62bfc2c090431aea35e4a10924d01aa06a40c48263194e16cc2788401134212146398c751ba509de1c1832916a603bc5b18a1d086e02842c0812d20862e1c5ce8b8f0dd6343c61e89af13b22aac5b884c104ee5124a10924d0352062412282571a0a121463a42778982287421b80a1173a2d4c0778b63171e04b45c383832086)) (q (ReplayFast.packedGroup 6 0x641b480af017209ec04191a528720f1467d925f222e477205cc083015e00641b485a5070602e45b68b69168e04743c2846101463a0491d8661142a38d471d8fa91f7216d205cc01907060ca404183690b4a04d42008377020e030405c80a28183287400e85db018226ba09aca1d003a047405191d30182288208ec08300320da42d280b9800228bc22f80b882230b048e940b980aa0e0c50e80b90b3a189c02d40b9865202b4258826108b901f63a692cd072201f2041c3690032169405781b3143a007404193d50002028c33081110d2e4a1401180c11442474c650840109ee02e2088c3690032020c9ea80af004209ec2d28001014606cc0608a1d003a169400080a30cc22dac3dd94b500462c2c00c89f11442363c43587830802377c22e8d97227d020e00c838306520da42d280af0366020c39f9045200244d4109811d01463a04060891f02222db46988af31b7e2c2a08ec38321060ca4258411180320e0c39f8329143a007433080c10d2e49544d7886d1a2e176a041c01907061694841832906d202bc0d98a1d003a00046ed920f0146084c083811116262bec5a78a631716012406088e7123e261451081351e1e09c480a85c101b20bfc12380828223169400080a3018200642d2838306d202bc0d98ddb0426420c1948a1d003a247c510880d0f7621ac42b84010046117413282f705de39ca060c01918f2325408e40af803222548aa81bd003222540888e4d1a4e1694057860d03a20ca41c184e3187e0f5406040af815e00620dec019112a33e404b809b003222540888e4d0b4a0ca41c19217024e0302096c4470f0103be3bd92971039016e0f6811b02a500661b4884300320f6407780a30b0219840de805b087a2bda02dc1bd01de028c330858100b6225490c83d906d20b9450a8e351c76250c096821f08da36d4577446d843e3ec2172c113014506f607780a30cc2160402d889524321fbc1ec801906d2290c5928b1d15d62c0c23080490b5e269c71d8989142a3e2491d91a50a2a1e4426182e5133503be02d889506d216940de405b8032287400e85a5108611b402d8a2f1b35016e00c836907b2028c02d8b4f01de2d2c3c2903280b7028c330858108da0f6400c836900b619842c08b251c6e2ca202dc5a5122e016c71b8a1515ee38ec6ab446d86d20f640298019143a00742d2884308be3554051917325321604330843d81c24b249f543d980320da442185a5143a00743138c11112a008413d83d908be353c05191ad09fa198443789c887b30da4608889504f6008400c8a1d003a210c21e8d9a837b00045178745187218343e683431a322abc7e092811829006623680a306d2287400e83d90e7e1d4400c81bd163a2c84594886f164d06f650e83d90e7e00643ac875108da028c3308369003a06f424c8d7f09b6189c1c483dd022628545078a1b1c7631cc45985c10b0216c45f080d501c6416427881df0bc5136e5798aef10de2be224cc12909b500661ec875108da028c1b4885d04f600643a886610b02044c50a8e3b0932355c57d44998226286c4598a151c761d646ef86610b02287400e80231aae40ec574401986d20f643a8827b10ba1d6439f846d0146287400e8a43163a2c0c5758b29164e3f4c00c885709310f6623680a30cc20da450e801d07b2183442e8c5f0886148c5818b290612377c011944d288e101c908452398be28743068443003a12ee10184999bbe008a1eccac308da028c1b48a1d003a12ec24c86611d1222541ec8369143a007458e8b2110de1a5c59392851bca0cc401144bb88da028c330858106d2287400e84db163a2c0c5908aeb00921a5c1cd8be3250a12ec06c84f11342283c9108d8689e31a5c639896717ea130431c8ccd02c912ee34b85810a4630342d88b27090a12ea26dc0a306d2287400e84998cc216040898a15141e38ec4e68c730b82355c330858115e62bbc806918f0bb62f84204888288db0da42d2806886d3169450e862306d210de3488e8302010da63558a1d06d2008c00e84371a42080a21bc5a510862874311843706d20074011846d1b21113618e887b0056441c52943b78046080c00e43699086169450e8623076e1aac21b8a2f014619841b483d9154e285471d84991a6a11340514499943a210c236cd4f2531113650e8843089a353c934444d8cc2287400e8d59109a45ca1eccb6d1652008435a8afa86d3287400e88430b4a0edc3558623086e28bc0518661096a113494c836900420f62226ca1d108616941db86ab0c4610dc51780a30cc217d41ec843d866210f21ecc3d9165110f650e801d0b4a28bc05186610b02210c5538a0f18e6259c21e869723a645c431b863908021ee427481570ef20ef4977906c887b2c845b486e7161500e634b8038886f335c0a443d99a9a0f7450a8e3b12860f646ac8db516d2087c58543d99afe2ba49d28af6876f4bec3118e831e62210c2d2833d145e028c33084b5143a007494c8d4d142a250c1b4802115f62e0c589821f1b690da66a68a0f18e6285c4fa89770612308c4428b812936102c2048d8f202a18cc3fe878b21790cf63118a1d19ae4bec0a442c78056009c2da42a981fe163a131ce95054a096675c83c0843b259c626420f9a4e0b1a0f8d1891609061e0f88187110107c63f487eb26a61c6c01a8e6b0e6247748a68a850c01) (ReplayFast.packedGroup 6 0x51e08f83311ece180425493931eb60df4735814706e205d47db451d87020ca48888e092755144e1308a7b23ba325c07544f7a49a4912135ca1f0e36047c361826a81930cac1c084151c122fcc064837689eb0c8432744f18e461c9c378849689c3477415292a489b72eec429931682b71e7c0ad82332a6211e47bc44d187da130e1948cfb23ba09841528edd205912fe952902c897708e463e90230a5a4ce2258d3bf0bf10d6e90384790e2a08cc1ad8a8c8933180c7a7446d9bbe1d0c51944618e4e1bcc0a641ad8c360e040d643a59e022932051c0a316f50a9e08182a70749117e1dc92e4821f15e4446810e88bb040c153839088a746cc0a6443d884e1f2221bc88d097d0d862c5896e80ef01e403b861b25ca1b8428e8f4f2416040a0edc2f903b6157401a40a585460a74052803509ea13fc1b0440f8f1e17a21ffcd77275a31d21e0c10319260e421b5c75b1b390d9675085450e4607d417bc6a523690bce19882f305ee2a2c1dd83ff06f90ade3fe87f9056e14542f4430b926a0c2a165c6f30c9d04d619b930c819f04d40678335105904d60678db30e8211dc3898f61041220b4067c82b086e033c3a084e1081e04d4165861d07250b2e23b82cb19c104d606784770596187c67040cf8e82232c09a882b0e82232c270847705961c4c2078a5d256e16f421e843701aa28342c88593020601446fe901b09ce06a41e08561019e0dac1c940cf8f721e0c3ef8393003a033c051802306ca36641ea8b2122e20c248268a24887b11dc68f880501ee4a2221bc741119e11dc16587410e26096c1308a5d020636ca207c477020608cc38943d98efe1deca4a8557245d0f561018b0283b307647a643a5820617342e8847301e201ea1c8c10314c90da678583a30b921c5218cc089081d0bbe3758d05166e0532176c8d112c10b96190810901ae3fd2170c6a50d8a115437e40478dd61eec5118a251c6a346c6a389f50e0209d468487fd089e011c74542c788c6116c67288e5257e0eca141c6690bd109c63f88921036f10ac0db843284cb0f443e687f2848f1e2c2894025804a00a413a41d183ce10ca0dec031000505b63f38b0482b331a407b8a38826b03dc89040d1a6223abc7d68fbe818318642218a1d145a25fc9a086da806300ec0608b810062186450e801d01a23a0c61186ab171503460608a5f0076287400e8031067602e405180d100463c3439b8a2123a62dac1208895243243b407ec94305650346018803b0172028c0608a5f17020f7450e801d0c32210c1ca83311bee03440098387171609043c28bb70e5613f450a8a0f1462161c4e68bc118e6259c2008409194221a41bb80b10f82041c40184c10bd610ec35240d1806200ec05c80c117020cec4218b1115ce1e0c26840c1807600c430c8a1d003a0cec42180c101a222543558837107602e407e813500460cc46fb8ddf020613441528ebb1002203c17686871a6e1b9209ac0a3080e1cdc18e8a211dee474c4108b0b14a6087c47c40fd81a222540188c110c3220dc3558a1d003a00ec19d859101fa14ac8618ddf1ace008c34987370749034650e801d0182080c011803b00620cec42181350b26040c26882a525de41b40684135943a007425d80c18062186474180310c32004c50e801d0076210c8d6824109fa123c1c3883d0172028c4ba858701820cc409a91d322fe10045c1924506ea1bac18c41358146047651189cd15550306011854b0e6e288205cc671281e488c2c98c2f294900ee018803b0eb215440b6403b8062284450e801d0676210c1018023007606aa022c7a9211d00ee32d940e806300640008b5d008a00c400c80b91612287400e8b59067604743a887570076513c02a87bb237a030419887830c4e09ec1c4882d22a232cc222844b02b1047600c8b0916b2287400e8ac315e203045af8c5f0d562d5c740866d168a0e6c7eb8aab091e01244d98969144e2624438883e8183006450e801d06761fbc080944f168a0cc4437882d005e2d5a05cc01916b24b0401d8e892796110a018ca1d00322d74000884316b60d2c05c828315e2099c44a86eb143a007401886230c1a2d145ab8e810cda0e6c7eb848f1e46384c6d782e103fe053205cc019108628741a58b5b00022d6402286650cce00745ae83dd149e0cec58494f30d561914a1e8b450c5e16a446d80af1446250c3da8eda815f170480a8632808b287400e801916ba00045ac83dd149e0cec4218d4d142a283c71a89cd1a8e31cc2e0901501721bd41a588950d562d140578031161253cc68a8fa1008902e650e801916b602e45a28623086d02e600c8b5b143a00746a68a0f18e628544e68b5d00022d6419d84b5015e1a445af87bb22fe52d45ab8d93004502be50e801d0c1a2aac5ab4083860e149a00cc0190172020c71780a2810700641b480af017209ec30680831086287400e85810cc2030450a8a17141e286c71d8d1b13ea31cc459811d16962e0c57b85af27d601ac22980d901be04d48fd8b81293640542e089bb15664b5209acb83169619842c082c7161e51d40248dbf1b4207d446486a50a4e2acc48a87c31ead04761b480af0032287400e85810cc204748fd82c7026a2bbc5a78b070f0a0c246c789a521d21f0c3e0917908c6159c4cc899b0c6617a420592aa826b1984722411d90862fbc8d640c18cc2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cc401e80a3164200862478092802b186400a8443002a008402286190006210c50e91fb06ce31bc12092688043005430c802f00420d9c6378679005e008c0018a1d003a186400a802118de47ec1b380a3080e474c5108c951446273442191ad01262aac9ef94511701008600a8021008b01fc04a40219be2005630c8a1d003a00bc0118021002a015c7de83d5008a164c7da86710ca248944168209018901161848a1d003a00bc0118003079a101c0224057802a00bc0118a1d003a101c01080570c3202e40468d250e7e4ffc9ef8093014502e62ec86191a4a287400e873f27fe25e2046ca1d003a00bc0118003079a101c30c83091a4a4ffc022c0a32426474a00ac08d004200bc50e801d1f7a011430c8b0b160616440de8b390e7e3dbc4fd8fb7002a1f8c39a4045805e008c0018a1d003a008402b8045007a2c82046c02f0046000c1e68a1d003a101c010861924b634945858b6d0e7e0c245b5842b0f762a5a010c02100ae090401780230006287400e8407079a023405180b916160d645b440b9879a101c34b91d3250e28a43c288b31469023601780570c3219e2010c0570482186450e801d005e00847de80bf1a49015e05c808d0c3200bc01180031086287400e80c114ea20f4203805710d621b43dc8693013a25d42c8928f1842268c9f3849b1d6647d49728683045e0a6c901877a80af000c50e801d011a030453a802f004604045898b83171650f432286eb14c635fc1e684070c3202e45118a211452351c64a894d1166457ca1c842d1792028c28d865d03c6015c22e88bf126207cc3e282950e420e84248883282030f34203897706b20c245c0842b29362a5a060c383017302340018a1d003a00bc01194471f7a0edc5818b25080e0d6204ac003108628740189298811b033c060403d807a090413d925b005e008c50e801d0006080ca238b03163a081c59480490612101c215895f12b6346c6398da110ae09143dc8e171fa500f601780230006287400e860d158e317c97d8a11112a228c0188c9b01722ccc7be8cf1014614ac8618aeb164e54d459294471606290c58e8d67287a101c349886d250a38b451486651166490445f403b853a0eec1df833927062f1c223803c805f00bc6178a1d007501fe67e81a680b304d487e89e3048500ee0018843003a028c01783310c3200ec02c8d4f158e023408b8b0f170601fc1c18a7504822da468e87b91a72136479992ef17a6096203fc07f1705023601786191a9e033c39f8d2514663eaa02cc02f0c32210c02c8443035600bc30c8691005e0cc42a884d91e660f644a54059805e00c401d8843003a028c5928b81098a2e0c02c8b0f011a2a2492d9268811b00bc3c18db30206136461592a505e61fb202ccb25098a2e0c5c0801d267a0164120886f09f900ee017884300760254080821b158e02345898a5b16522b9c08bc117005d086e421803b012a040400e86f5014606f410d9299164e2c0c4f08b212a6a225435586450d2e304458e8aeb130e123c71689b3073604de4c48136843700ec4218095003a1bd401784c500422e2c4ba83830dea007401783311b66040c26c8333153a09141ec820508024b8c977926106b9040637a802f0c32353c0098100812b1bd4017861910861fbc04a8d4f020306f494c90ff25ca0cc46fb8391045609da04ac01d038a1fbc01d86f5005e186442185a5012a2dac4bb81bd18c6297c94c8d251b661da408184b50e2e328204ac7850dea00bc30c833100fe296c59a8be901f20f141f482131d964b94987407f8fde210c01783311a7220b4977810320da098a01dcad3005f0e1c03f8019020200bc10d8b1e805f040404a8a2f005e2e7c01d838320220e8c9628326843700c403f4101812a287400e838700fe28bc0178b9f003219b4740803b1612028c198882d0202349c3e683b90e8a2c7c9468733047a0c4c2a18dcf16b64b443bc878315cd040603f801916122d7c1378383163e086c373810116b509be03f801916be0a3c578801d16ae2c2441e8623168a086c2ce88d11366289413785e0851f1d2c39f859d0435025650e801d070e01fc517802f173e00645ab866d1d0200ec5848331071202544168a6d19962d7c184821b15861cfc5ad828f0f0a0f141c688490752363450a421b80322c2458f86e716b61cfc5f64095871228741c3807f145e00bc5cf801916ae00ec58480a30662483c083811b2a1a20b42258445012a1f441dc89730ef22d6c11f87830f362b9c9018b1e812b01fc00c8b5d003a14bc5af402f943a0e1c03f8019066218342a5802f07060cf413d809504360d2a04ac38700fe18342a58331003200bc19e827b16be00ec5848383061220b426190451c8e2d6c4aa9064805f2c7c0de80951e6200bc416454b8032225461c8cf100622c7a179c41105e51526224872f019a0df229bceb500f500ee01d83879086000a0d9d2ad0e1d00ee960803a82774054260403b807601fc00c813b070e28741a58d4f0e9a498c5618de0807704ec2218e8900fe00643118895007606cc58f403b8eb2110c74483871586188c44a803b00a6498a12cc259077514b60118b3e8a4f00745cd45239cb20a9a1d1c32906f22b7c90743718baa0e8c23c870d2a610d6e788832b1ce61e5c1ad8779014a333a1b0c7ad06420d820a3c11f028e477473593931aed) (ReplayFast.packedGroup 6 0x17ce1c08f2e8bc717fc22484ae841b252c10682088bc3111c22c807a8b8f05e426983bd1056140a2e1c44d1a4516fe34985028b7b11d488845bb87aa14622d6c4710e1d168e1e283dd10c2069a2d0c65d0b5d167e5198dde8b3b0f0c416459b855e377a2ccc81102f5087610e89a081ff0fb490a8cc101fe0d7c1b1837f12a9136610483748833136420c80348a270ca41c08a1f05ea384408f8e530a25165628c946f0145164e30f8cd88b1705744c6456f8926116c79345539baa0cda2a4c333019a0de2150c78302560ca43ef877b0aa64a3420d90210542152441645538f061f7c3bd859706524ecc7c28031006a2f6c2a98f0125b23a6c39d82bf06da0d7224bc6330155092e24b897d13021a94125842686d7185c1b5409f8cc2160404f456b8e1e1c543ad8a0c894b2c1409281230bf2129401a45638b0244ac8d2455d8e8e0ca446745578ff214543fe430f8c1600dc187803485eb384417a8a1e8aa307bc22c86e0800f1c9459b814d000e220a2a5cd091b9245fa2a1c4290a31137e312804f09be417c2b9856d140a4c441c642c785460e32040c697010100ae01582c680bf018c02f40a1904e0282132c73d04c90176412805c828715540a141c783c6071a022cc2b0089032678580c883d30e040f443898d5e0e2229cc07524dd14be31686c6803718b400d41818c5a06020bfc62d02fd14ae3168d968a0b18b428240a38cb2028a28cc6530145140e32a80a28a035274051417b82f6028a0b8c171014513f633e80a282e705cc051417982f2028a27dc64b0145137633d80a289b31af405144d38d5a028a262c6a90145130e35380a288b319dc051444d8cea028a223c6730145110e33880a28853140405144198d72028a20bc50301450fa627d80a287ab27fc05143c38b32028a157c593014502062c3808080bf017c1574025804a2272090c00b024109963cb8264856f0f1c226402980520ada1dfc58117c50ede8eb8458828718940a142018b020802146c61f05190ed61988a6e838f1a640e343b38b0a1e4a05bc617016d0dc63aa8c8c819317dc1b840c3818603221d4c2f91529009e01383b2858b03cc162404181e6010209cc519027101ce1c08072846f166c11b41c9839213720a8c38102a10e8e01588c2872700a445e4337806e464a13bc33704ed0b0e3a382c281cb16fc072439180521eba1c6c33120590e262c88a46870f0dfc92c43838c3e33421bdc595140d076e1c281da86cf1a3481e43558f4636e21a5c44127ad076e08f84f323ba076a145c04f0e9e0a2a193d30308520c9a19ec6570145076e12d934906f603cc254938d03b6180219ac25306f50a2e12d833519d20a2c8cb8e6c825b047c27991dd1efe22bc01b82570a720c9c17882f9025a03ca193c11f070a0de217fc2eb06f9000600088f4817b000405e42f3800226b2176c001188103a600080e8851f0004965427b8002105a13cc0011f3109be0008ba884c70004a0042598002509a123c00128b9090600093fa844f000498d421b8002495a10ac00104f1083e0008aa2841300041c942078002225a0f8c001162906f60008a66835700045c941a780022e620c3c00116a105f60008b6e82ab0004315414980022d82095c0011655045e0008afc820300043b640d780022e32062c0010ec903060008b84817f00043b740b980021d9a052c0010ed5028631b863b037e4a5204ec84f1756282204ac10301220e444fe85d2811b1bb4419407f8ec241ca03ec4450e2901a6198801f0832134c6d98eff088a1c5411c913f1c420d54537405786720552022c77b014a1de201ec483150100c67c28e9e805f0a8c208817c8047000444b80a0803b1eec84340198186028a00ac07501ea3b9a009c1f1030d000e0028a208003000c00c8843143a00740178023002a101c1e68031007a2c7c0008d27041e47ec5af8b5b0c1a188c3c2929314621ee403e866c8003000c00c8a1d003a00045ae80a3002618343118b5700422d12009c0030032210c50e801318de0d2a01ec0310006006400a81bd007a2bc43138d12807b000c0178023143a00741da895d0e9a0f34203812908560bf46a78de11b0500c60178023143a00740018019002a2c240188b1f037a0ed44ae903b16be00f46658af0807b000c00c8015005e008c5848031163e287400e83b512ba40ec5af86ab168a101c1e6842b05fe10b451089af063a06f45278f5118762d5c66a88f91182190410a80d7025643343274031802a000c00c8b09005e008c1e68a1d003a101c5278843067600c419e8b45007a2bc4024804516be0d64184917d197a2d6c215895f12ba258468d8c9513ea3684652824703ea089c03489110146199c3044045802a000c018860d0a9500f61e1827a8063000c00c8015161200bc01183cd143a0074203884300622bc401e8d2716be05241ac8309168a2d6c215873f05d900f600a800300322c24018838316ae28740178023003a101c00083a30146041c50040318652000c00c8b57143a00bc01183cd003a101c608889516be0d641848b5b08564f54347895b16ba36ec0514015802a131430c8015112a290441b8003158e00c44518a1d003a00bc0119447164e101c022915f1462285434989cd007a02744c34045805e008c50e801d000600545638031080e2c9c44a8a41163a228c30c88370f06)) (q (ReplayFast.packedGroup 6 0x35402c807500c20a4c2fc40758192007482e86030b222ce495d80590d0a173406a823f0dc201863498527025614b418e83c7080e01841a34059a0ba406c34286030b221734047823f0dc22a2c01b401d8d0a032400e8617026206cc081805908ee175caa3807507060564aa0807b262a15cc102813d027e050c91f4075803a185c342805908ee175c0d98103019248cc6fe40598366040c157857d003a032429381ab025605f4060869700ea01642968241063a09b432b80d680b3030406481ab0d0a06745118e350502035c2a589f70dd612141228059026a0e1426f82131d2501d60be81b3055e149c34b80c1019204ac0d581bd020607cc08b80750a5a0c741e384071dee231c7928a23144228a43768943129a22cc3278345073a10ac49683011ff901d6060817d0a4e03240d98103003e0abc342801d0c2e06745118e3500ea0a942eb844f08e64c44430930b0f060e9493580d685030324130805904db0e1414541b3803a1a14051c617026220b2047c6850c2e50640478074803b032429381ab025605f400e882b055e040c34b80a30a5a0c741e384071dee425c5118a2103e2250c4a68253073a0a4441782108147040c157882b02fa032409581ab030e1a140ce8a231452351c45980a304da186c14481f106120a0406b81010f76123c2598a890e4e041c3c1824503660df2140c103105628cc130854d0b464c54215870b08022a42136c17d030e032423683f701ad028e157817d0356061c06080a304da035c247854a84db0abc081819d1446273434b882b0afa28cc13080bf070a3b949a48413020e09b42f5419d8d2e3282051c103003e05f4157882b0356061c43780d71466098405f8549050209da00ec0c90a4e1a146ef819d0a5a101c0be812b0356061c00e869710de024c84b80d7090a34ac0f8401d8a5a101c09583c702fa06ac0c3859314462884514894d1166096481d815703e2028c28190ad0d2634ac00e80d68b27101c0d5885710da1eec349879f1d5e035c2a185af0c4506762968407019204ac1e3831d02fa1a140ce861b148a173407b90750b2a474c510894d17764caa0cec0c1019214b4203812b078e0c740be81ab030e045c0ce85870126474c792871d118e11442438a290dde0004459909287ef21bc1fb454d8e0e0562144c10310560e14129822d06ea4c542d5919702b21c1c14443f78d0a18ec75742bf823602b20cec685019206742c983f717760afc42c86a70baa4e8c2a645938352067c2ea90750145067634293cf0b2641d40ce86828b27165428c86cf0ba1077620981dc86cf1a1453e906708d203b407b836700f6164430d808f17760a6c3bf877b254a141426188ad0a065254a04408f811e164c42893128d4f41d43bf452389860abc83b851880eb406c03a81a907de37f42914075a616163c03a85228d0f4a942824683a746140a31dc2af0d0a4c443418c07221e41c4051454da036140a292c37f0d4d136e215842d03c61a1a1ecc5050f010e961d28505065e07ac0d7806f03a639aa1abc8270c7508fe292854c81932efc11f83ed10aa032426d86d522222efc42a85b906ce11cc1f6885307ea0fcc1948f350c2e02dc22e85d720c20d5c2a48fc104c20f622dcc0f90b71136e36a852d0a4e101c79a84db02fa06ac0c38db3055e2804437810701ae316c35544db865216443bb905c847f2efc11f86851e6a1b5430b886126163abc0d5852708ba3bec3c187a501f6007c53c82af0b22136c0f8895502fa347454487b901ae1e047808504847f29c408b8329030e3cd40d586850daa21849858eaf0a4e1e9c3d280fb20ba0d8c1af817d04260dfc0f880bf047e36fc00f891d25ce28ec63982af22fe035a356c3c100f51aae05f8a3286d3165c3ef83b082b737dc59d836281931e7c064815b07da444454f836907810bae194822b05d51aa62038a008b7311cc2dc46a7865220b4348c591020609cc199c25306650bae129812f06f20a1c0eb82eb083d1a3e37587bd18d91a3671288b088db11b4081820904c20cca343c1e511311a0e15786832036028c281851f27451a0e15785d10baa1b3c28f851889bb14847ee84c8833b1374157930b1d5e067483a85d48d030a1c144876100a519f61f4877e8cf71984515467982e619dc782817a8cef105c3bc4629878618a233ad2ff08f519ce1518bce8ce31634734864e8cdb52c4905803507aa134c28c465b885214e4905864a84931f0c12446538fc2194a32cc77907d201ea32bc6eb0f763d2232ac417014515ee8ff80348a5314a42bd44b38d2e161c24784b28ca710a43bc465180f605cc281464b8bc20f54316c429098a1462315cf4f01ee10e2314c3e90a31189e22182af14d1188e9db8db31baa3e044084621892619322d7cd2b0e86504c38743af889a16ec051882d10c2134c1d7421d8cc6057410e85ae8b7711342dd45fd8c1617f230fc65d22de113230ec11700923f4230cd4b32a5a0dda2fec75b1c9647742fe8e91024512be7bf90370c0642a459c92250bf24aec25785710dc118564c58186823b061c0be8611023a45c2308c17b0a05183660785790ea63f8c950429f9efe2ce49b786e2841b20ac8ee829f2976097480e811f0419182635985ed0dc100ce39e87d7006644dc9468a4b2826129c72e4607806a1f5c81045f7832a19ba2fac69729dd) (ReplayFast.packedGroup 6 0x740a481ab0a4e061c0de828f0182012c04784010816101c204852d06623adc72b84df01fe04ac03a80d70f7604143dd858102ce195c240869b0cc6125a0b3c6eb063e0c844668d0713b2339463c816e820b1bac6de90b7091a122418f83210001023e02580c1003a052414781ab0a4e061c0de810501ae1eec047812b03ea11341e184c30a06055c7bd852d02ce05ea0fac6eb0f7616044358a23144a28a471a8e3b1a8e24ec4fa88b318522adc1908341043e23bc2da417b889a0f0c14584df0986140c2a1841707de0a740bc803502f60ce41dd82f92911023e060810501ae1bac0d585270f76012c00e8149051e061c0de82150a5a21ac5118a291c6a351c459926b1852023c55b8d090d1e1e0c3c481f5048a122427a858112760c94708864f022e17bc1e584da842b0cac1f681670313348c72b829d097d059e3dd878324d624644e541058096030400e8149051e0414296816702560c741e382150312090210ac3c7063a11341e184c30a06055c80b894f128629646a581f103d704b408b4189825616040969105022d051e0a3885b10c2395c34486cb031220b48ee801f290e0a6c3434189905612c20b3c04b003a052414781ab030e059c6d991dd04c2384408b816b078a0fd40c48a79017e07c46638309009212144b1842a82d747744308e570d1608bc7c1416780961e9c5dd87a51cae0fd46d9832923ba05ac13080bf1dba1ce439a85290be217b40b381eb0dc105ae41691dd04aa08ac76e821106c6480c2948773263e068c3048214828f11341e1828b098613d47758503082e05c45dd41058096134403ac01d066202cc0b584c913ae30ac022803723ba0ef40a3931107e2041403a82ac816710447ee87e109560ffc76e404b818200740a4828f0356149c0c381bd02fa15fc02584010816101c204852d06623adc72b80ff025602cc06b87bb0dd6380c4ec821d99ca31e44b7816f850a30a2059c57f08821a5c228863302d605bc8b887b90ef242b405983b082df288c1008e351c76100c49c416b86622eec5eb8e95077a0eec0b5816f0ee60a8c01a84a70e6602ce10a8ee5017d012e00e8149030e05f42bf80c1051e06ac29381bd1086012c06b87bb1362380c93f89d90f121e1c63c8d870bee16ca025c01d0292061c0be857f01820a3c0d58527037a0a04296804b23a61aa434b8093144608742438e351c7616cc20180b304b204ac5e0846684b314b40be81490d5215fc8e98a231c7616cc0598d870cba03042018a29116638d40498487020e096443083c518b609f67a581f084b30cec3c186fd1f521bbc3fa82b50725012e00e81870a4e06ac0a4828f018205f4140852d04fa04ac12082dd009600740c38527029205f41408259105603cc6ea8417075d012e025801d030e149c0a4817d050211345dd819f04b220ac32a80f2809700740c38527029205f4140804b05250966296812b078e0c740be9107022e096c1c29349057e0dd2025c52d02560c74226857f037a210c3c18bbb1b961bbc376804b1f5210944e580db18e61a944358e630491012e2bf852d02560c746e586ed0dde0f1c11081830a5a04ac18e857f037a441c08b81ef09f2159488180d501b606bc3528157117209640259123129d13e6013866f1f7509f6226801d030e06ac0a4828f018205f4140852d23da09f41e2885322220fd41f9865307d219f41c194b105221ee401a885709a6288419e894d02ae0e8213ec4f9017e36cc13e83d489f353146d9822b07a90a062bf81bd050204ac22091d30d2e024c5118201090e38d471d89cd178216cc2018ff908cf193449c4441889a119c22084d3098a50441c1803507e205cc15185750f02105c19c42818afe0cac1f684f923a6288c71a8e3b1b0e16cc32e80d510c20a041b144f987da0cac22684672616134c26281731fb513de307942d08de1de4a588d2f24163d1c01b855b0bfd13d6226828b07d254c2275c32906fe08e427b419d833a348a1d6ce57075a3aba26fce5709860f0c145850307d205cc03d44c98fc61f8430c8035099208240928d5a81ff0cc41f680ff1c124c2a220c7e30fc2124422044b381562292248c4d300690d4e9338dd706a608f21d6c3ad24cd11b645288990f120b5616a87fc88cf1134220941106cd11063f187e1006a05e419e83e90ee24c4a1fbc0ab07ed100e2c08f1e87ef159c44c87fe874b4dd462d81d701590e0e5dd865886cf11341b383e9082e4c4403d815902e6163a1b4c3c30516105c783420d89c2477410687ed18550d9e60c85ba864f1e7c32d844d052619b41f4931085e3130c22683c30516140c1f4817326224c2a149c44d10c108fe9338fd504c208fc735428b89861134144c3c30a310a063c182131f51097650f80fe847f0dd408f8208836732a408b419d9cae187c11d91a882b30f5430841438fbe1dec2cb8369215a1d0c8e38a0d102203cc7a0413f82ae16fa09ec31f09e904c60b0846681db124427588fa8193100c849408f8f0e35c203ac4f90ef1018633c81790fa101661c2812e803b1b5479a8685003a164482e86031672173402c8ba50a42110401a80f301da097409f82f100c218ac118821080c3007402c86850c0616442e68ba5088203cc59c8521006a4174076825d027e3d9c1938367189e02fc6f44059803a4174301859116724aec06486850b9a))) (q (q (ReplayFast.packedGroup 6 0x22cc51289f5144225b420380c1037a07c41848d8f0ffa10ac0c787830f120f14106829310c21a7c29a8c42808f06ac42b8a291166288c6a38a2102fa05242bf80c1037a099c02380d70dd632c4750816712dd011e13389cd1c7638d4203817d029206ac0de874f04b609b439c819d090a410434f86470c66013200ac17d0356009402187b90f761f043e180d7008e288c5128a2913ea22cc4e68e3b0a5a101c0be801d029203040d581bd096a248c12081f106520c24215818f078a029c0ce8381002a0d744aa92f0814f18cc02580ab22d21ffa023c1ab0f861f04731864118ca14b477b8693080e474c3dd87b9089a035c0d58043124609040f88db30652011c18483d507ea07cc6bb8261049e1cd410784cb0dc2077c9a193ed0862084c4af8d1b22590136486857f22ce02ac455806508c61bf42d987050dde1b1406d8222808f2eec1c180792a61009602184b5003a06f40d58149018205f42bf8025014e04ac0f58a23144228945148d4713ea22cc02680d70dd632c475093c5045e0624158827902120c8431286a5122a0934184821f008d062609581ab003a052425a8188833b05240be857f036506260de8d4702fa035c37593c5045e3a846588e35257e15fc158818904f2102c19086a5122a0934184819c809b05f401280a703d604ac00e80c1008611040a4817d0afe2884158810902521c645118d1b035612d410a808704da07c4184821f225a09d4127804d1176246a084c17d0d2e288c4e689431c76052408b85db0402038465581090e3e0e8a10aca29116628944fa8a23139a05f40a481ab037a12d410a840b1f46045c13681f1061234740c7822c842b12d40de81ab02fa1a5c10a8148845f1024180818f0ff208b63c4820c842b28944fa8a231c76100c100846c83d704ac00e8149018206ac0de9171088207ac06b420d8aae0b520ffc6470c6617a4055846324d507ae3758a6122e215fc4dd83a70c6619040c489d913e23a8409e8933134224fc7ca84b28313191c4b886410dd615fc67282b112de0d8409e845b1c9e23fa053c025003a052406081ab072a0fb40c481eb144628845128a291c6a27346a3896d13ea22cc05380d71962017c658817d0d2e15fc32b81ff0dd64f147508d07067606f4421820d01fe3e8c08b800d1c1202eca0f930a841b10241809031031e155c1f340ff8f5a191c05d89710b4d029e0d58043011e1e0c6c781f101131d3c0534025803a05f406081ab072a010c3dc87bb0f821f0c06b84412822395c044820d029205f42bf8a2302562f0451488b3139a346c71a81ab0f76035c3e187b9096a03fc2058fa3124607c4184821f213a063c89680251226093a07fca2513ea28844b68a231c7605f434b81ab029215fc0de84b5040203fa106c04302fa1ee40d587bb0f821f0c06b84412822395c0448a2513ea28844b68a23139a38ec00e8149018212d41f6930b03060fb434b857f037a0e5407f8fa31c12045a07fc7c30f8209243198ccd0096118c32f850d016a16d2044c69701ae00740a4857f018206ac25a85c123a6130404486330802246c45b833101fe248c09581f10612087c106891f1eae44b4026824502521362106c1bd19ca33ac15883490d8a3a3c00041f587d214c20f5c32b10d6100475b8e5701fd06763fe8557084506261f6844d0b860624985877302e64ac20c4c3ed065611342e1930b0f4e05cc1b385751d7a131401a417b87862eca0b3c323064a0bda0a3c31f029901d6195825c809726641fb4043803a149c0d581490096010c06b87bb00ea05f40a3902f0a5a040442b8a231286059c095831d078e05be6a581ea82cf010c0d5852701ae1eec0a3852d10ae288c71d804b003a40bc080807502fa1e7c0a484f5047216047bc844f285a1de41d481670b423aba0b3c79f07e64b7c27984ea828f0074293804b008601d40be81ab01ae1eec3cf808f0256059c0a38a2310d610041068dde82cf25643cf8e5710aa1b64365829d0a7212fc045882b0bf1051e71d8149064e16043cf8eaf2622051c22784f72116045a0a3c79f1ef21c3c080822d2881023e19583ed031101d60d580d70f76061c3cf81490afe21bc2478327052640bc29683c508a23804080840710ae1a841338e61144628846a3894d28e61c9c1ce82d90299010e025801d0356149c03a8043205e1d0c0f8830904821e7c6fa808f285a059c75786d9028d059e3bc87b90a5a101c1e290cb0855023e3cf8f79264650541a9943080870074268808f285a010c2008105866208fa047c79f0efe14e490583ac80870c9c4ac879f1ef21c3c6eb8043141a4a943bd872d011e1a2436c82370a09023e3cf8f791bae2834952812b03e20c241098eaf0b460fbc6778353063648fc11f407580961e7c293801d00ea1004203852d064e377c198852b1d6e395c7578d232622023ca16846f0ef203343f0837d0b5e1cb452e8fbe811f375c18640758292061c0be879f0356149c03a902f0e8609040f88309011e474c0498a23144a28a471d89f5116604146c3865d248e3aba082c1f10612113c25b9415134a1ff472b9248811f113432982932a620fd41f983e925be0cbc269833d24e60eac73540758f3e0c9c8e980931446289451484851c7627d4459819d025601d46c3865d0b4634ac13e40758f3e113c25b8f791bae283434681f08097) (ReplayFast.packedGroup 6 0xf8c110914082c3003c06080d70dd6069c09588270352288429389d912820c8418f81b3037a058422d84630746009c43b866b12a5058600780c10256035c375831f034e06f40b085091a9a342c41c41618cba19842618161003507ae1f2866b01c6435a0d9c00f02fa15fc29380d70dd6069c0de8fd7035226bc4ec8a2103820b7c31981b304f224cc50a89cb084202a4a8f85a8836715fc37581bd063e0c843d680010bce0bbc22d8883043e277465541a999ca31e464a822912de10840548321074627042d9416780ce16a44cf864d0ad2115424484b880c305cc75d806080370f0c261860b0af2006c3704081886e052409580c102ce0204007860f034e06f40ed811f03e205ac330847e8103052409580c101021f343a481f1001e069c0de8ae708fe1e0c330817a8103003c0be8527029203040d381890352198404041a98f9a062479c8efc831f130c1e18f7e82f7194c33b84ad01e635dc0bd41898f9a1d1c77e8343093a0984079817b87aa20b20b5c4c3078617ea0b3c43702ce052408b800f1f96061c09580c1034e1d240b581f10a5a28dc18e83d3104637320b7c519082e05620b6c4c302f505ae3e687491bbe0ee48ee824304c204d20b3c00f037a069c060812b0292045c293817d07ba21ec070852d02ce1e0c3a487cd1bbe07c46158da707aa251c64391a282cf03841ee8bb51536285418f83211c76250c6ac8cab0e3e19ac1d14161878641ea0a6c2f509c638420a2c3c30832150c28181790069034636286fc818f16cc49c80db1031023e28f850480fb39e40b685fe80bf3d94165896e801f1b54007404b8c1e045a021c88b0dfd00eea9c823900fa031a015c37f0c25009622d83a30c9a0c1c1e481b7009500762c08c7912da16c405a8c4c801f007400788930a4e05243cc803b0f620304095805f01ae1bac012852d063a0f1c01580430b0218d441481f1129205ba021c44d011e0a2c26183c310c6182c045850328161802015c7b1025614b418e840701ae1bac3cc889302fa09e42bf8a231e5a18d44d781f1008600aa055c33109b9023e22683c309860a7c431403b8f32224c01d408788b60e8c32788330cc6005c6264075860617a201dc85900761132032c4d303f5010e34b85f510e6061c3dc85790ec2205a01dc7b10f32224c8f78c4710b2010c72a803b1cad017e3cc87cd0ef6010e4498c0905b6145a01dc2c9254a1dfc15c85048057224c2268c08804b47bc007401baa3a140a00ac17909a6140a007c043002a009402f879f001e00ac00d824080571e7c00783690eb6021c015400f801e017c01d8db323ba05ac2de932280bf182c3a08ba301e6019201dc51d00e61ecc23a932280573efc2fe805f0556126c24f8e550a09006e015949500364ae46ef84e10fd9006e04383270f3e182c00d8eaf1d2a395c34591dd0075006e98883f108ea0c3400d85de80cb1d042518cc724cd017e4308fad0e21003e3ad95390472399c0d48ec118d2003a012c0150086007429381ab029205f42bf80250a5a101c02f80d70f76215c5118a21144a28a44a189f51166019403a812b078e0c7416e8a191e5a3dec8d081630a8901d63dd852d080e06f437a884305f607c41848a89031e155c8cf88a080cb1e7c296844d0526011c1e29111025601941204025803a05240be857f0356149c0de80150dea010c25a88430f3e0c9c0128087011e1a5c06b81f1025600ac3dd917f06122a245118a2119be250c6a3896d0a2a3a8405585670a6614d43f6863d02ae2a2a02fc07500bd02ae4cd899d132204f47ac8794810f1e7c3ad8e7501a101d63cf874123923efc23a846b05561924282406594321d6c36b405f889a1e7c02382930e8247247df85cf08d60aac0d280f3105a0f5427d8cc7098e0d2c37040478ae611d40fa402b8f3e50443bd8e570ad6190c7574025802a1e7c04780430e8247247df847508d64c440688339141a12fa00ac0c1003a05240d58527037a010c00a860b0bb212d402680d70f761bac012852d10ae288c5108a251c6a351c4fa8d0919621214122805f014e1604796893b025638440158267061202e40288e7f0ff900ae19285810f76215c5118d471962342451488b3144a27d4510896d1c6a23bc05540258182013406b86eb029206ac0de84b505e21604032812b004a24ec32b893313e6288c34d869d139624fc4dd8f95008d009637587bb063e00940a2802b043e3212012c321063e16040de81f1025a045c0708025196227646008d4719ca31e451289f30b8240544dd80470002198c043402586420c7c2c087bb00ea288c5108a25145238d471d8d4712da27d445992bf1a1223bc08485b5004a053434e899280eb170480a89bb02990196198804d0c160fb403a80651fba396c35786b70bf2047c1b791dd05520d7a055c10901561a740b08c4c82131a6c29e863681570c94191814d04960c0421d820d02ba0d5a053c3c3098617e2026c04d014e1f8c01b40a7809a4e1466d406580ea01942088036810f116c2da4065866201d42098411006a1adc2b6849f023e0dbc2af830f07f609ea026c4a31aee40848ee80371765011e31981ff00ca012a00ac0150a4d009618091b107b6083200ac1ab004a14b400a8857145222cc51289f502fa00740a4857f018206f402184b5009a011c043822e809b06ac29688571452)) (q (ReplayFast.packedGroup 6 0x3d4c14e87b9201d01fe02e81a7025606ac0608785036609bc8a08219176e283c6398a1b1166285c4fa80bd125600bc29682130dce07c413b8ad302fa0cc40e2821b142a250c71a81bd014a045c84d86a50d8a034422a807f030e1a5c0d740a5866209b41c282c5050a457401a84a726f100be4dd8407052a3112011c0230e3206f40d380c10256149c13787ef02ce14b402e8331005e05f405281f1043e2b9c3c187cd04421de41dc8045010242b483a92e5030e1cec12280ab0bae186c0cb8117123a386a055c0d504b2369c20080fc814b1d24011402f86621644301838901562ce47ee8619006a42ac10440238a4e06f40d380c1025609bc3f78167041605f406b86eb0a5a01742d282210d2e161c052802f004607c410f8ae70c8a50f43c780ef0cce088c2f7813b11b2288c51489431a8e24ec4598da7278a0c840738f510c8d008e0be805d037a069c060812b04de1fbc0b3852d0442161c34b80d70dd6099c1418022805f14b429381a70cba4b94425825d0f3a0a7450a8a0f0f721f143e3877d127631cc4b384e90642200c436402384ce05f402e81bd034e0304095826f0fde059c29682210b0e1a5c19880d70dd6008c08b807f005e061c2478e2d1c2636bc3ee839b028d01fe5da8a31142a100471a827d261e1bf2017c57904420cc43c1802f0132104c0ec827d0bae11a423985052416040c0ba80d2805f1d842bc87830fa230ac40d8311054d008e02e81bd034e0304095826f0fde059c296822101ae1bac03f8187005e1e0c75d8bb50366060c0118a14805f0cc402e802f0826046c0f6914904b20754022880b0dc100be3e8802f006a1de406e90751e7d03761dc853680ff15e43b0804f00fe0a347899518814b082c0be805d037a069c060812b0a4e09bc3f781670a5a08842c3869701ae1bac0d281f1043e2b9ca1e878f01de1974052861b0c2e0372077c84b1a2a2854507831f0642250c8f5896705320d32052c0c10256069c02e81bd0a4e09bc3f781670a5a035c375820b034a07c457387830442029406e857923d2437c374819b039e2a2c3e880ee814b01741108281014a0a143e882e6850315e48f486e903da1f44297881d0136155415d8312834b05f411085870a4e1a5c06b81a704de04ac1338281034a0a0e30d86171fae045c0c3839b091e384c3ee8daf028f1f1c0a342818cba4b9412e879d053a38920d2c26702fa08842c386970662035c0d3826f02560a0408b81a5030e123c7168e1307361f746d7809305c6051a0d2c5790ec247a486f86e9033606940e783bd0fa2100440b878314610a061408285005e0a0a142c3310826046c0f691490dc6075412c42838fa200d42b886e90dbe07bc2aa8f02850315e401f91e90ab201fa110c2af08860054030862d072d082e0de81a7018204ac293826f0fde059c2968ad300b9059e18e8005080e2574510886d232221ac47c81b9121e0b5c10f8221061503760be8187091e161c34b821f0dd6069c0de81170092384c2c48daf04160b943e289cb13060c7c06e8a0923c6059a011ce3523c61bfc37e85ef043211542c6813d1275003e007802284fb003c2ee427b801e12f213ac00f25ed098e00782f284bb003c1764259801e4992127c00f1dc5093600792f88497003ca484243801e098a11fc00f27f108de0078a8e845f003c69d4207801e081a0d3c00f034d08b600783f88453003c1fe42238f22103a10ec2af0886146210ac41523564652017c7d1005d080612d8e21070a0ed20e1c483006106be02e8443055e06ba0e0c6530b8906be00a81c2835306bc3688502832f237463985870d2e45c45fa81c113a210f20cac195032e0d32040c7cd0af21d1c15e405d801e0204060805d04c606ac00781a70292006433080d70dd61e14095922d108e285471a8e3b199221e400781a70032468c0a4405d801e069c060812b010206ac0a4805d0fbe1b9c0f88161801e069c00c86611246004c0c3929d02f9017600785270182069c04081ab0f0a052409581bd00ba25744f88a2104de2edc8a08a150432088471a8e3b02c202f64dd81b90179058637c81610cd6038c0fd85b50642116c3524161850617a41db846301b616d2063c3e30442438a05ec647049222a47f0405d801e03040d380810356052409581bd192a45dc3c288470152339426a8ceb18f206a402e80c68103030404080d7029204ac0b0818701d2085421b800f01ae1bac0d381bd0fde149c10e85850b0602f411182190c9e08a411082010cd217ba114c3e50cd6454a111cf75185102f600787ef037a069c293821d0b0215fc0be84c30afa038408b80bd1ecd0876375821d090207ac4998dcb1f2226144ec866913961e4406d86fb185208640b34215842a10dc2934215801e1bac0a48827043a276437d8985034e06f43f78215230616cc3c8878f071d08560078321063e209c3758149034e06f40718341067e2ff48f58669142a10840b34161886e05820fac79d0bc1058604081490a4e035c060816103e908062c286d3074616a42db8c812a3d07d6007812b034e07d400781a70dd6083c09581fb037a09bc10085850b0617bc32782290432276451083451282250c43b420f8cd21422100c6eb12de24cc49d89d91442272c50782b31282547c43a41fb87ca19ac0718ff682c3003c09580c1034e05840fac7910367) (ReplayFast.packedGroup 6 0x198406b81ab04de06f418e8f9701ee04c42b18d4b01b61bcc08b8671025a241c06981f081c7005435888a7024a16445de8552810b0214069c30903a102f61988415003237dc6ef810309ae3a542ef87e5049e067c28280d2802b149c01780d7048604ac00a8149017a14b4071817d0a4e00bc0d580d70f76069c137812b037a047450a8a0f1286351c6398ea1137629841d38641027a09e41a386f301b6193a08ec1a701ae00bc0d58527010605f43dd826f025606f41a89177015217bc07e8a231286351c750813d04f21bcc39440fd937629841d3864681c70cc40a481a704de017c50a8a0f143638ec4a18d4718e622cc0dc802f03561eec43489bb0bb2069c137812b037a020c07e86610b0240543238641023a17a47ca80e3104a04f4a1b85b4823b19041cc878b02ce46f422984f081fb17640c786a3022e25044128d4a80bf05240d3812b1a9a044c32e84c30786047420b8518802b149c01781ab01ae1eec1218207028a05f407e805f002a288202fc02f10d245c434982af0886189c28c850328062f9c36f40158b4a04ac0d38c9519d62ed46a687830cba017c5768195055e196c0738213002a45ac2cc8a8a80bf069c01781ab025632545da878b1a9a33ac04187bb04de06f436085ef0d2e161c8bf8a23139a351c750813d068e3fe402f41458a4e00bc0d580d70f76056451088570289056609581a7000a0516569852c823b130c08e814502b24acc1188f08832320d413881910bd1016602c816c83431ac43018b392339066e0d3812b0a5a0f4c18e86f501ae00bc1238011142a283c109893b18c21c4438a86f308ee04041338545044a058c485818d925240220bac17d0bca045a0b6c1031f35059e3c585651ced051e22387a107d2196c3364047888e1e84023411d8786130c2f086290ca104668438e7c81fb149c01781ab01ae1eec121812b034e0904296826706d600140c389d91442123c4c58e63081a0e9c23040f7863a0f4c7fb40858b0e021434c815f205502a683f9177015217a2073c0150c5a00d2069c53900f502c63308847141e259c31c407f8f2e1f4440d402f886e00ba022c7d726b900be01780450e9201fa045c0cf1466375441684cf1ec1019620988f2808b019401780d3034e04ac29380d704de1e5c045817d0d2e161c02281490cc2415c08980778f72283c3bc896709d218da022c1a70256149c0be85870d2e1e5c1378395206e061c24780b1008a045c5558fd7012626bc4e6840919d625b4511909b22e2371440140458826026419881a704de186c0f6811b229203dc12c81d5008a01dc3dc807b04ba14e432e837b0a0902c60be9037030e123c2c386970f2e456c1ca80e70fa200d49728c2b0ef214cc08184e909fe1554058811d1556024c3e389af12da200a045c79722b6069c01b8ad30292044c50a8e3b01fa022c06e860f2346038408b408ba2b61f4401a8c2b0ef2138404584ff26f503f63cb8753206a1eac6ef846b23ba1384282920a81e30b0443440ef86622ce40928413062e4772073c7d10771037604c86b3167204942f140d380ca00bc0d381bd0256149c06b852d063a00141e9895d144208b405e84071dee170442b814923a6230447c939708560ad40be80d50426063417e890f0b521e5c21c82cf0cca0a448ea406d8c0616442e68479244a42a425786af189e14143cb87d10efa4c7c7524065805e034c03281a7025614b4002852700da045c07780dd005e039c04c8a21063a06f439e840710ae23e43dc821319121cca06ec1a7025614b40de80dd0c0621ec0a440dd87862ce2036c02f00ca04ac07781b1034e14b40028a2112ba0c74293873d02520374036817d029215fc0f5840723223bdc07e885681cf069c296800512ba149c39e857901ce19742f08263080e46443dc82fd2301039e067814902da149c0d380e7056e045a077c1a7025614b40028a2112ba0f4c18e8527037a00bc03280ef01e21974221814904c607ec20381b923223bdc43d80fda72e243c92840f180ca1f5c017873d251a00d4017873d0ae2340c262873525e60ec43998261067a129c0b88a0b047a307a077c7d70e7a4d72073c579034e0014510895d0a4e18942038ef7272e1a4c70c406d9b4a0abc221861b00da17447c38f9b01ee0a5a06ec3c30c1e3dbc08c816a80cb00bc03280d386621e5c030865b22b63f7401a90f70bbe17841ea801481a32a2c01a84d303da046c0ee40658a4e019409580d7029202f429640ab8f0602aa05ec1a7000a28844ae83d3063a06f40fd887b080e215c0dc842d19aa1f1c0f040ab8cba02961e184c30c5a146404584170c020494a4f812280cb00bc29380ab034e09bc0179037030e035c09581bd08860abc296822d063a101c00288c112ba261451080d5232206e442b85d105ae249c30d848f014a0192055c443055e00543cb87d10cee0682052c75508860abc3cb9035014a16b423c837101e205c40d485d0814b1d5472540658f2e07c481b818708860abc08b9027089e175438a901b141a0194281407f87a228347c6405d89fa01ea017c4370047149c0118243040e0174060812b034e09bc0d58785228208645db8a151c6a250c5078c73143622cc50b89f5017a02ac0d9892b005e14b403f8ad3014a05f2055c1bd0c36185c08b818721360b82052c65d08864b9481f86970b0e)))) (q (q (q (ReplayFast.packedGroup 6 0x50e1d28002827b000c50f8e1104c233dc07593f48263000c00c87410fbe0d5475f92b70e663f04250849d07b104ae001874101160f541308233256e3b1c4a54125855e022a044c0890005045600183d50456391a04dcfe30005025e04d80970a5d044e33086be807f000c2bc87470c4a0e2c027803f25220b0c24e811301d6045208ec00325ca16e403d41138fae4d3c01a40918006096c1bf855c808b000c2bc87470c2e3e4c1948343008a09840138103012201049728ebb21a6276a082c15d0cc60f2c71c40f7835a000a070c0030c3603e453894350bae08fc222847c81b7000c1bf833281a709ac00140d180060e041948be914e203e41198275241e040c2ea84712a19031e00183290ea615e481a83550e22206c235823306260ba409182fe801f000c0d6823905f654e438a85c9001d02f635b8cf6816b1014920407f80061e5c33b8779286620b41ea823326461c443a9942c808f000c2bc87530f2e011c81a83550c1a1c44235807b04664f641ea864b008200d4232807e8153238400140a78786022a03cc00308f201e43d080a713da02da053c0031e421c5411c8100811b105ca19408b9b66000a042c003055e110c10e841707d22cec973405f864a1932017c003286a009c2bc8617016e4f7486f921d100e092a014c51b0d29009e001861708b9008e0c7802303ea006a011c3c30c162ce4053816b0fa2127c24d94890245005e214855e802b000c11a822b25ca1ab2008d25b0005001619d80038006149c002804b0029001601180030a4e006401781ab034e09bc09581bd002a14b418e800512ba27c40648017029216048d2866103f6285450780f70022250c63080e10262045c60d81f106120f3c21981e71206241431980290bd215042a3878b1ea5005e29680030a4e005c0118015019e069c137802f035604ac002895d019227c400185270e321f7c0a192f30f0607c418491bd134a06dc29d87ca804700bc0d5812b034e03045db8a0f18c2285400a87190dce086c0f887850006149c00c81bd004605f42c38bc10fbe471c49190ad018e08dc3c08507049e0a44100852d063a446c046893a8047000c293801780260052001c02310ca000c01782070356069c137812b037a005400b81f104820c24013814900be28845128a29192a27d44598bb51a9a044c05481b708661e0c32e824903be07043fe84d31869017e0d3826f000621940118017005e09040138149035607c4184812b040605f40de8e63074e26ec21386330c8e267c0548a15142e283c50d88e913ea259c45991910866100402f86970cc202140c28c4c80bf0cc401781ab061200540de81a700be1ee43f08e1f060a155c3fe81790b52159c068861c80bf4acc2418f110bc201661ea80e6804f0cc400a859b011620b46fb8f41020604d415289e70e120e34013877e802f00540be802f035604ac0de81a70e86330c3dc80170a5a017c0a4857f00b226bc4e68c95144602a407e405f802a1d0c66187b9002e14b4198825b1a56396c1be810702fa234c2cd40178256069c00281fc8007008c432802f0356069c095800303e20904184801712ba4644200805e810b00bc0d3826f234a283c4b38a15128619842c081ab025618c432388f71212021431c886703ce00a46da4085834e09bc09580b502ca0c847fb405f820a005200bc331192a056402f40038256069c00a92f31faa005c3dc84010a5a000c435402390ca008a025c3310095016619892f304b634ac72d8485136d012e20a87df0079009e1278504802f4bcc6958e5b1fa90056025817d01ae00bc0d581a704de0054095801900b205240898661142a285c50d8e3b1a8e27d44598d59022e005c2968415066200f43dc89b91d422acc0d8811b010a0ddc2b18ff7070a1bcc01381f10612155a042cea1104a0c7c19090310e4212540004017802a00640d38661009605f4095802f0226285471d8d59143622cc5078c61139a161c06b81ab04de06f418e80f7026203242b180db0de21bcc33887ad0d4a005c46f902880b3005400c804b02fa161c06b802f0356069c13781bd0256016420a8331017a030437587850dce2edcaa4827f03e228544ec82151276438c0638a8106421ee41b24059802a0064025817d0b0e035c01781ab034e09bc095852d063a00144ae89af13b2032402c8117118e1c740428a1512761bc43798c4b00010216025817d01ae00bc0d581a704de06f400a812b003241fc5da8d4d15da1e2c0c885e90b523a84323864d092a1bcc3904059834e00bc0d580d70096005400c817d0b0e14b4095831d00fa0304137800512ba03244f8822d037a021450a8a0f128624ec6308c310de21bcc09880d31566038c0cd87830f4644846c792e503de27a40f8816d0302074c02c40e38cca199c2d488330319034e0d387bd1242000449581631ffa446a042c129034e00bc0d580d70096005400c817d0b0e04ac18e807d018200144ec895d04de06f483f8bb51a9a2bb43c581910cba17a42d48ea102da2414494898f03e620cc3269009129e25444a1893b12d630c4042839080fb1bac89594508097005435881a7025600640718149022628546a3894301ae09bc069852d06622f6c3dc89b9229a049412287230e4e20942428d4b009601f2069c02f034e0054095801901c605240898a1b1166283c6308a151286) (ReplayFast.packedGroup 6 0x6f40d38645287a101c1e686eb0cba199c33285cd0b5217bc22780af144628845138a291c6a25344598c6b016a085c45f858d01da017a07ac1a7000e07c429680c10a4e06a4051817d012e052437b80ab834e06f40be857f01ae1bac293820f0c8a14b40558263250a32943e286a1142a285c507842704f218fc4ca83250f5a0004277845b087d02ae0d381bd01ae1bac293820f02fa1914a1e866b0bd20564350869f0c8d028e0d480f480df15dc3e281e30d45001e0d380d70182028c0038129029214b40d68115015605f40ac869302e203a40298155277606b431685190a06105ca8e806f102605b4957803482e315e43b081710cba1784131879d0622362a0b8c1ad022a075431685190a06105c037816d006a095c1bc416d835a074c19a850082b3069c0de817d01ae1bac2938ef7250e4a1451187910f1e19ac4e682790b52410419283230c4102ae0d680070146035c0608129022a149c2ec802300a6093c05581590cba1784131879d03660c443dc87c50f8e0a1c33b86a304ae097c0d8841e82b3008c2618195014a140c20b81711d7502ae0d380d70182028c094852d0046149c94380ab250904a60d381490a4e14b41e686eb0ac619842c091a5064a0c8c1319285142a1f143e3869d1c76469c000400781460524293852d01ae04b40be81a70afe04a413380c10dd605440c3848f041e3f5c0b686a1000e0c8c177817902b22762003c0c10dd624040038bf882f306f406086eb046e06d4177416d94923bda051c1bd034e14b42938407079a035c06086eb014605b40be86971e4a474c94392850646288c51087910cba06b44e6894d02f2017c827818682db06b40b640a38a5a064c29380d7055e110c0518085803605f42d280c1030e02140d381bd080e0f3477b9287250a288c510851b0f221b044e6894d03163544413839e8037110c301801a832703e411881f70c3607d49ad80f30ba6064c11c41c383860522112c1490902061a0e1cd49030d070607d8d1f0449059e0b3803481971f7c0e681c2807700646ef852b007501a601d87a103c209441da80cb17a100ee6ef8415039a19cc01d913f15020df44dc8069019901e603c81cd082a3a54799407983c2070403c426584ba1cf43e68265206a0d2c399425987aa377a12ac08b07aa08fe130821482e707840e68bfb077605cca9540e7855e051c22181e101cd08f63cb808e831b164430182290319023e0538ddf23ba138400f8259011e482a10cc1e522ca10ca073c62d058e039a0d7c1cd035e0954986419f835a09346ef415b839a105474a810302b5006e00d852282ff08fc11e807b053a1a9a0a6c9d71c3e3ad401a40c3839a06a420a8377043226e426b8a812a1a2a2c061819f02fd000e0a68002807700ec001402b8056000a12ec4bb00050966991800284a727b4001415b82b6000a128ce670005093e1758002849b1a44001424b8a26000a124c5f30005091e17a8002800b0014150406980d2000a120c35b0005030e0618002847f0f04001423d88ba000a11dd415000508e64ab8002846f00144df423585f6000a072c0e5000507de0fb8002801b0014006407380e6000a119c355000508c61398002845f0e1c001422d97d2000a075c0eb000508ae50f800284533bec00142259e42000a110c89f0005087e811800283d307a4001421d800a0e4a10dd5390005086677f8002842b3fb4001420b849a000a104cbc5000508167218002840754240014201aa1e000a0fed493000507eea24800283eb50d400141f3a6d2000a0f5cc5b0005079e9ba800283c3481c00141dda406000a0edcce30005076600288d681f703ec00140f981f2000a0eac329000507461ae8002839f0d8c00141cd8656000a0e0c3eb000506e611d8002836f08cc00141b3846a000a0d7c22b000506b61bf800283530e040014061800601841ea8cfa834b000c3cb915b06aa50ea05ec00308860abca1a406580060e041958e111eb6047c03280bc823b000c5f48a7105920fac08e41a38f0602020a8c15100050656261828880c3000c03081948337000c1158276832b0a942c792070f3619f2097c0030d220ca4541871b025e4da42528376827b000c194813c8283000c5f48a7104ea05020c8c7e10852284a0c6c591093100fe0018d811d7600fa0c2c00306524734214934506e904f67ad82f51c224734729826123ba047c64b813c83031a4c2a8409780060ca407c8a7117d2186c0d68a7b047e0b2413a820526b601ec07082af03de15e41ba86e1012e394a07ac0030652053417a8a1f023e183ca22835d006e107c0e694550bf617fc07a823f01ba13341178608800f3004003417980061a4419481f70c2e117477d8253045602dc188868082db000c348832903ee180c59c8efb002a0d7411483110d02094c12b833682d71314248416780060c3c35b412380060dfc12d8c5b03b64e3402982eb0245058e0cf833c810b1a4c042408d80060234045815d07aa448400f8261065a38244a581a302aa1dcc37486e30a9e4c720aec0030652022c053817b07aa387c9b3801f2646134c9a186748227044c4234159992a0942046c0030786130c2ce808d0a31017600182af282a27e402e85d4828b0ec49a240e38a4a000a02fc6670cca16a402f80e2812b000c2c887cd0c060e2477d8b391d76181c25494890129)) (q (ReplayFast.packedGroup 6 0x38ec1eb87f4803f000c3e6817a8037063c00d80030352075400c87cd0e9201840c280550a1602b408d81ed03d2052c1bc8ebb04c219dc075401b800600fc0d181a7000600fc31285790032149c03080810a5a3aec0c09286801b3f2c00140098012000c39e809b25ca06346d2807b0382033c51985d508e23d1413080410f2e00ca004c4370042006c29380090006008c006817d0052007c0168e6b020e049c46980990f7212b46bb402d800609842008413012612149c740298cfe006a011c04500050086030801b834e06f4293852d080e0f3400581f10012045c06080030e321fbc0228187001a05f409281970d521a5c0498a0f12b6042c942848b005a199445f400d8006011404a400b8e92000a004c4370012000c3e6806e8013064c00181a90496025a001c4370005001e0d68605025d000e06b85270006001c005800d0292006c0be81a7037a16043f780a903e200840c385f5091e26c47eb89af1366102c2048137001100860d381bd01521a5c33085810dea1fbc3a985790f5608cc0d2807b0f72060c82b917101e20f7c510869512da143c31b401b801608f4001400d8016000c003852701ae1e5c7028187001a05f434b848f00361ee408c401b82fa0ee497282410802024a005c1a7037a001c001852701ae14b400581490b0219841318407194a4a143dc87c50f8e1e5c0548a1514361a7434b864703e238ec68d88b302fa028c0638117030e0124082806b00e9002e29680030a4e035c00d840710ae288c5108d47192a2534005817d001b000c3cb8e050c06003406e87d0803714b400380030a4e035c3cb8e05030e101c00d802102f9006e3dc800d80061e5c0c681b9102203cc7c586031c0a001c06e806d0b96401c0e7400780c206f40d380a702fa000c37a852701ae1fbc29683cd080e001c0a4800d0f72215c565929314462884334866b1a8e32544a686952026011c4128614801b001c03f8002800f149c2968407014e05f400180d7000e215c5118a211a8e32544a6800b834e06f41e686f50fde1e5c702818713162094652915f20260e7c0c58028800f069c0de82af0a4e14b420383cd014e05f400180d70f721e5c054877b0ef238140f8829107d2061c02e848f089e02f42218117204e26144c1894d0b1204fc1d04003834e06f429380d701821bac0038395000605f400d85870d2e00340a48661004607c4a1e8645041e00dc0058a231442273464a896d24760d4462686370446019c3238995037613b424985ea8017069c0de866102fa1a5c2c380d71cc6474c09d864110ea25c450a8a0f04f2259c626800b0c6d008e0d381bd001a0304001817d0a4e006c34b81490cc2035c6db8187000e0e54375802320ae45c407883df07c2288c510878f0c5e273413c896d11ee313405d816502a20672011c1a70182000c0be852700361a5c00681490cc2161c003839501ae1bac3e287c70046045c1cd856f0c62109c47b8995003a083c51084ed23a63d4c3c8802e8047069c001817d0a4e006c34b80d7018200340a486611b6e05440c3400d8006006c00380d7037a05f429386970b0e0e5406086eb00ca07c4322802322e2288c5108a271a8e24ec4b6898b20f23a8439093c5030e003407f811d02be0434205811703c62352011c0c10a4e1ee4037845f004501be22f861b01f207d42eb8103054a0474886406582fa0734293820903ee4b9401191711446351c70181870336009a011c1a700de00b40be85870f8a1f1c011884710960f840324023834e06f433386650bd2008a037c17d0d2e285450789cd18e632840138aab030d008e08b817d0b0e008a032c1a7037a045c0be822300470e6c3234003800e0e5406b80c10a4e176400181170036008c0f88011029206f40d386eb0b02198401b820f0c8a50f403780650bd216a42f7864711e2263c057869d1446288449d896d189a0284005c0bb03b2002c276406f837a069ca1e86eb081621d43238641142a286c2f483991c76351c49d83e103ca037c0cc8e23017604840ec4037a02a1f145118a211a8e25b40848720805f06f40d3840b0cc2160443a8647142a283c1118e3b12ce037c2da81390c6d008e00d8003000e035c0178209004500be1338037005d019622b81a6806f182c0e681ad01de45740b3402f834e0524330858101821bac0c380e9038608948348bfd0f221e3c71d81f9142a0d4410e40238c06164497282290b9a3aec03d851f241605fa001c007025a183c0e680650352091c08f822b00e6000c02a803702a617fc72d81d103de09ea00dc061000f069c0de80d701821bac293852d080e001c0f8943d0c8a03d408b801b02fa008c34b91d3250e4a145118a290f1e199c6a381c70bd24f1432340238036001c07a805103e214b4060852701ae02ac0a482af0886021431685790c2e48741148ebb21be2054017401b834e06f407a81170182149c06b800703e250f42968407079a1bac00d8149041e008c33091a504c64a1450d87c50d3a22cc45f4023834e035c296800703e203d400d85d9022e03042938645080e0f34375802301d2017c3c180a50cba098c037928480bf069ca68915e8037069c0de81170182149c322852d080e0f3437586030b22006c02f8263250a32942bb87c50d261a7450a8a1b03ca359c3238e351a8e22cc111848508561bfc134872480bf) (ReplayFast.packedGroup 6 0x404110400d8006069c29680d7000e061c00081d51e663dcc07181b702fa07c40688101091e045c38887130f06113c81392831309002e004800d001605242938007030e000406b8015003e05f42bf886f1c02006c1ea8693224211640b7401fa3ba022a00ac003036e08841138134801b00240d381bd0a4e035c00381870016020c0a487bb000214b413183cd080e215c94986690cd6288c510800d0b5227346a3894d02fa53bc247869f0d423984393863305b20e72005c527001614b40048007030e000406b8ad302fa21bc073400b834e002406b85270f7600040ea83cd080e215c51488b3001e07c40d681db0015003e7a580088017000c0ea81ad001e03941004007834e002400081d5000e006400581490cc200544238a1713ea007c2968415046a07c46c787b90079007e0d38009079a001c00c800b0292198400a8847143622cc50b89f5142a38ec25a800103aa035c416823503e2363c4d289e50f721ef400f817d0a5600840118117016a45a44f540238012069c00087a10016001c00c81d5105a00540a48661108e285c4fa823503e2363c3dc801f0a5626942b081a90406483c0ee950d0e1a11240e440218012069c00a80070032002c0a48661108e285c4fa8001046a07c46c787b9061207544168a1b11661de489f844b019a42fc1be401fa766075441686b10266300c440836f0d6d0056005800700021e0c00a852d011e00ea00ac1a7001206f4000823503e20c2406b80070f161e343c18019001605243308581096a37bc50a8a17141e286c6a389f512ce22cc00a87fd003e05f4750802120f220ca010c1a70cc24a7c626853f02ee13b200fc1a7037a00243fe83cd003212d4069811721d2032421585e9041a1f3c29a8636802b00240d381bd0cc216043dc87bd0f7e1de4274929f0c6e06fc2c5400b8002075423b8617105a08ec0058252800f002400080d70a4e1eec0038149002a08d40f883091b1e27c44f78c9518e6069c0de800901ae1eec8bb923b010644ec1f085e901fa029c0be4015834e06f400480070292035c29387bb096a00043c1878d046a07c4184800d02fa15fc00a801b0cc21a5c8b8905719be288451283e112da27d431b85350419006e0a3865b1fba05ca00ac1a700120c24293852d079a101c47e400d834e1e0c053808f0cc2098a003c00901ae149c000836b0c4e11dc0f88007151205f411d818c800f11dc30b878304a608ec11480b68003000c0d3800901ae030412187850dd6071400c8007030e005400681f10612006c0be801f022e01240218213000214b40ad83c52a92212473d8359142a1ef418c89cd02e900060d3800901ae1bac18487850092010c10b858728a20f3402f937300fa286caa484550f7a0c940e38000803f0064061820b01c1006e00181a70012035c06086eb048600640038015001a07c43c286b1159e14b41e693731d3a0d6200ac1a7001203040a480e91d61003600181a70012090c00681ad000e03140c3801901ae0304375878503aa07dc1268053045e0c5412281a102fa161c24791191a0a041c4ec8377192a10548af852c800f000c0d381bd0012090c00c80d701821bac3c2800703e20c2400a817d0b0e007c08b801b02921984423809d142a285c50d8e351c7627346a382d3116608647d1892f03fd006e0018009034e001c0f8801f022e014418480b9096a035c06086eb0f0a090c2d28617003614b420a8021142a285c50d8e351a8e27d445986fd0fee269487485111cdd008600481a701821e144248847078a197474a80268037069c004878528a2006c02f401f8006069c00481bd0486006400a817d0b0e001c0f880d701821bac3c280c30a5a51441e6805f00fa285450b8a0f2a920c941918e3513ea259c6138a09134a084c288822d010e052200ac003034e002400381f10172090c00c80d701821bac3c280d30c16014400a81490cc2211c916801b942e113c4fa939109cd005600182430d62182c2c88b3d16721c6c2bd40078006069c00482430032035c06086eb0f0a001c0be85870036045c00a81490cc219ec423922d142a285c22d8e351c7627346a382d3184e35ec7d1892f03f2036400040158006069c0048243000e006c06d8117003205f42c381ad01ae0304375878503aa185c1268229004e02dc00a865d03fa08140fd884724f20f1429684e5142a285c50d8325064655240e384351a8e27d43fb80008037000c0d38009037a090c00c800702fa161c00681ad096a035c06086eb0f0a075406181f7009e189429681130292016c1e6805f00fa285c5078a1b006a55242318325064627d44b388b30a66021c0318024800f00340d681d501a6001c0b3841d11e5003620d81f28017448497280fb0bad00260d580038012000c13281a7001205240058661003600340748bad20d1003600d800b001a069c0be800301221d1c00481490cc2211c50a8e3b139a361c2278579021e072479c85268037069c00481490016198400187190fde00143a4852703e2068c0c380e90042007c00d4021834e06f406080090f1e052400586610fde045c0249069077e269c111898900e1007e0d4822b016604f200dc17d1b0e065c4d0400b834e006c08b80a7001607c40be8009000603040a48061031214b40c380e9079a01241d9801f0f063aec8af805f1d96060c50a86ed1c6a))) (q (q (ReplayFast.packedGroup 5 0x415a008c001000a275c003874123921b3423a846b0826078402b40038002000c00281cd000e033c00d8f33044e0852007c001000a0954003400d800200140e68007047e499a002c00100260044003800d02621f7c00c81d50116001429581cb238e4084399803106da080a002c001034e0034002800700221f7c9d981d50a5a0f3400581f101ee3ccc0938e6b0802470c007401380020044003800d02621f7c2cb877b215a075439d8f411f8250b411d40118002004c006400580020014006c003034e149c296800b03e200341038407079a005400881491bde286c459800e8023069c001852d001a081c2938407079a005400581f1001e256c63991d3002205f200ac1a7000207542938007024a022c0ae83d50f0644840db8261146211641088693011a1dd40b1400d834e00042938007019e04ac02681490cc205a40be4007801a005420a8006802b000400680cb000f000c000800d0fbe002c00380bf0e6a004c0a24007834e0024003852d001a21940608785001607c4a2883cd26e6285c50d89f5116626942b0853b002a045c05a80c90f95005600480010fbe4ecc0ea800b03e20c2431281a926aa00c47c28035080212842af84ff085e471c6bb81df06e603ac0a7400d8012069c00180150016005c05f8187001a030400d81490b020b4200dc59f00010056006801f1fba00043f084291832005200bc001009a00240de81a70042052400b852700360302010c1bd0012069c00b84b5001a073429380c1001607c42d28f7302fa1a5c38b8ca11e65005e006801f000210447ee816b09421f842b68016803f000400481a7001607c418480c102e6111c00f87b91c3e37b41e285c6803f05cc22381cd1ce63c441518058803700e40be400d8012069c29685270182002c0f88407069d002e000800b0fbe4bcc06080e302920024000800b0fbe0582005c00104ba149c006801f0002069c00581e704b6067c00d840102923b74088817c803f069c00680c1003e05242c086610012069c0008149011238dc0c3401f8002075404481eb03ce096c0d681d726f2093470f91cd083e048ca098141258d006e0008fdd03cd005600081910c950036000800d035e0962006c001001a07ac0f381d71c3e048c0a1400d81120002005c009034e00043c18785043e0302003c71900030004003800b003200346ef80c3003e005400d8068803f000c000800b00f200360d38003001214b40058019001a05246f78a15139a346c71d86610b02035c003818700020754416801b02fa14ac2478d7b20d2179c06a844f020e086c90781f1020206a4184871326ae045a00dc0030016001c000802b23ba) (ReplayFast.packedGroup 2 0x34295817d0b0e149c34b83950022061c228801307be0f840058507029a17a431781b1098223dc00e8a20801700240c38003000a001c6ef800b03e2092400a811710fa1c5200bc1a70292149c006817d001e1a5c48f891d059a027a00ac44508f5004e0d3800f02921984006817d0b0e149c34b91a500ee)) (q (ReplayFast.packedGroup 1 0x69c006817d001e161c2938697000a001c001814900121e0c3d0811101620784200815717f5002600481a7000206f40018017001e052433080051bbe) (ReplayFast.packedGroup 0 0x2000c02580048007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471313 : (runProg 6 (evenMask 217) (s2471313,get4 s2471313 0) p2471313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  intro h28 h32 h44 h48 h52 h58 h59 h61 h64 h91 h112 h113 h117 h122 h123 h125 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471313 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z809 1),Z3839,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1534,(R Z2222 u123 123)⟩,⟨⟨(R u7 Z287 7),(R (R Z3263 u123 123) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z992,Z3947,Z992,Z992⟩,Z1744,Z2365⟩,⟨⟨Z471,Z3467,Z471,Z471⟩,⟨(R u32 Z1172 32),Z4031,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u117 Z1892 117),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z632 u69 69),Z3651,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u91 Z1404 91),Z4147,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u57 Z2070 57),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2911,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z863,Z3882,Z863,Z863⟩,(R u32 Z1589 32),Z2265⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3321,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1043 117),Z3971,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1778,Z2401⟩,⟨⟨(R u91 Z512 91),Z3510,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u57 Z1226 57),Z4053,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1940 70),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u70 Z668 70),Z3707,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1452 u61 61),(R u121 Z2109 121),(R u117 Z2785 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3104 u122 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z896,Z3906,Z896,Z896⟩,(R u65 Z1670 65),Z2304⟩,⟨⟨(R u65 Z396 65),Z3375,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),Z3991,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1824 u44 44) u52 52),Z2424⟩,⟨⟨Z557,Z3564,Z557,Z557⟩,⟨Z1277,Z4088,Z1277,Z1277⟩,(R u7 Z1974 7),Z2676⟩,⟨⟨(R u7 Z703 7),Z3749,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1479 u125 125),Z2150,Z2814⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3209 u122 122) u125 125),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u91 Z939 91),Z3928,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1707,Z2335⟩,⟨⟨Z437,Z3425,Z437,Z437⟩,⟨(R u7 Z1129 7),Z4011,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1848,(R u112 Z2483 112)⟩,⟨⟨Z596,Z3617,Z596,Z596⟩,⟨(R Z1319 u122 122),(R Z4120 u60 60),(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2011,Z2692⟩,⟨⟨(R u32 Z742 32),Z3792,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u32 Z1497 32),(R (R Z2191 u44 44) u59 59),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2891,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z826 65),Z3861,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1543 32),Z2253⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3295,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z999,Z3955,Z999,Z999⟩,Z1749,(R u112 Z2369 112)⟩,⟨⟨Z478,Z3472,Z478,Z478⟩,⟨(R u32 Z1181 32),Z4037,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u6 Z1909 6),Z2580⟩,⟨⟨(R u6 Z641 6),Z3656,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u91 Z1411 91),Z4152,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u57 Z2078 57),Z2766⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z872,Z3886,Z872,Z872⟩,(R u32 (R Z1608 u28 28) 32),Z2269⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3328,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z3975,Z1057,Z1057⟩,Z1786,(R u112 Z2410 112)⟩,⟨⟨Z527,Z3517,Z527,Z527⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4059,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u70 Z1947 70),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3713,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1456,Z2124,Z2790⟩⟩,⟨⟨⟨Z161,(R (R (R Z3180 u58 58) u61 61) u64 64),Z161,Z161⟩,⟨Z905,Z3912,Z905,Z905⟩,(R u65 Z1681 65),Z2311⟩,⟨⟨(R u65 Z405 65),Z3382,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z3995,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1828,(R u112 Z2462 112)⟩,⟨⟨Z570,Z3570,Z570,Z570⟩,⟨(R (R Z1293 u28 28) u58 58),Z4104,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,Z1979,Z2680⟩,⟨⟨(R u71 Z714 71),Z3763,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1483 32),Z2158,(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z952,(R Z3934 u60 60),Z952,Z952⟩,Z1721,Z2346⟩,⟨⟨Z448,Z3434,Z448,Z448⟩,⟨(R u71 Z1142 71),Z4015,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1852,(R u112 Z2487 112)⟩,⟨⟨Z607,Z3621,Z607,Z607⟩,⟨(R u91 Z1350 91),Z4125,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R Z2035 u48 48),Z2696⟩,⟨⟨Z766,Z3823,Z766,Z766⟩,Z1512,(R (R Z2195 u44 44) u59 59),Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2900,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z840 u113 113),Z3874,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u91 Z1571 91),Z2257⟩,⟨⟨(R u71 Z308 71),(R u112 Z3302 112),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z3959,Z1004,Z1004⟩,Z1758,Z2380⟩,⟨⟨(R Z498 u27 27),Z3495,(R Z498 u27 27),(R Z498 u27 27)⟩,⟨Z1202,Z4042,Z1202,Z1202⟩,(R u6 Z1918 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z648 6),Z3663,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1421,Z4157,Z1421,Z1421⟩,(R u121 Z2093 121),Z2771⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3096,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z878,Z3898,Z878,Z878⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2283⟩,⟨⟨Z368,Z3337,Z368,Z368⟩,⟨(R u6 Z1071 6),Z3979,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1797,(R u112 Z2414 112)⟩,⟨⟨(R Z548 u28 28),Z3524,(R Z548 u28 28),(R Z548 u28 28)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4078,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1952,Z2639⟩,⟨⟨Z686,Z3719,Z686,Z686⟩,Z1462,(R (R Z2140 u44 44) u58 58),Z2794⟩⟩,⟨⟨⟨Z188,Z3198,Z188,Z188⟩,⟨Z925,Z3918,Z925,Z925⟩,Z1694,Z2320⟩,⟨⟨(R u65 Z412 65),Z3388,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1110,Z4001,Z1110,Z1110⟩,Z1835,(R u112 Z2468 112)⟩,⟨⟨Z577,Z3595,Z577,Z577⟩,⟨Z1297,(R Z4110 u60 60),Z1297,Z1297⟩,(R u71 Z1994 71),Z2684⟩,⟨⟨(R u71 Z723 71),Z3780,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1487,(R Z2166 u122 122),(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3236 u59 59) u64 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z975 u28 28) u52 52),Z3938,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1727,(R u112 Z2356 112)⟩,⟨⟨Z454,Z3441,Z454,Z454⟩,⟨(R u71 Z1150 71),Z4021,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1879,(R u57 Z2502 57)⟩,⟨⟨Z613,Z3629,Z613,Z613⟩,⟨(R u91 Z1356 91),Z4130,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u112 Z2045 112),(R u117 Z2729 117)⟩,⟨⟨(R Z786 u96 96),Z3827,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1517,Z2207,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2907,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z854,Z3878,Z854,Z854⟩,Z1576,(R u112 Z2261 112)⟩,⟨⟨(R u71 Z312 71),Z3317,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z3965,Z1035,Z1035⟩,Z1769,Z2395⟩,⟨⟨Z504,Z3503,Z504,Z504⟩,⟨(R Z1215 u96 96),Z4047,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u6 Z1924 6),Z2594⟩,⟨⟨Z656,Z3689,Z656,Z656⟩,⟨Z1436,(R Z4165 u60 60),Z1436,Z1436⟩,(R u121 Z2102 121),(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3100 u122 122) u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z886,Z3902,Z886,Z886⟩,(R u1 Z1647 1),(R Z2299 u61 61)⟩,⟨⟨(R u1 Z379 1),Z3352,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z3983,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1820 u44 44) u52 52),Z2419⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3550,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u121 Z1261 121),Z4083,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1967 7),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z695 7),Z3735,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1471,Z2144,Z2806⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3205 u122 122) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z931,Z3922,Z931,Z931⟩,Z1699,(R Z2327 u125 125)⟩,⟨⟨Z425,Z3415,Z425,Z425⟩,⟨(R u7 Z1122 7),Z4007,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1841,(R u112 Z2473 112)⟩,⟨⟨Z583,Z3613,Z583,Z583⟩,⟨Z1309,Z4114,Z1309,Z1309⟩,(R u71 Z2002 71),Z2688⟩,⟨⟨(R u71 Z730 71),Z3786,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1492 32),Z2170,Z2839⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3258 u123 123) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,Z3943,Z986,Z986⟩,Z1736,Z2360⟩,⟨⟨Z463,Z3458,Z463,Z463⟩,⟨(R u71 Z1156 71),Z4026,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u117 Z1884 117),Z2548⟩,⟨⟨Z622,Z3641,Z622,Z622⟩,⟨(R (R u91 Z1372 91) u123 123),Z4136,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u112 Z2054 112),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u1 Z800 1),Z3832,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1529 u96 96),(R Z2217 u123 123),(R (R Z2881 u52 52) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2887,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z811 1),Z3840,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1536 32),(R u112 Z2250 112)⟩,⟨⟨(R u7 Z295 7),Z3291,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z994,Z3948,Z994,Z994⟩,Z1745,(R u112 Z2366 112)⟩,⟨⟨Z472,Z3469,Z472,Z472⟩,⟨(R u32 Z1174 32),Z4032,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u117 Z1895 117),(R Z2566 u58 58)⟩,⟨⟨Z633,Z3652,Z633,Z633⟩,⟨(R u91 Z1405 91),Z4149,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u57 Z2072 57),Z2753⟩⟩,⟨⟨⟨Z35,(R u57 Z2926 57),Z35,Z35⟩,⟨Z866,Z3883,Z866,Z866⟩,(R u32 Z1590 32),(R u112 Z2266 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3322,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u117 Z1045 117),Z3972,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1780,(R Z2404 u48 48)⟩,⟨⟨(R u91 Z516 91),Z3512,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u57 Z1234 57),Z4054,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1941 70),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u70 Z670 70),Z3708,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1453 u61 61),Z2112,(R u117 Z2786 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3158,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z3907,Z897,Z897⟩,(R u65 Z1673 65),Z2306⟩,⟨⟨(R u65 Z399 65),Z3376,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),Z3992,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1825 u44 44) u52 52),Z2425⟩,⟨⟨Z564,Z3566,Z564,Z564⟩,⟨(R Z1290 u28 28),Z4089,(R Z1290 u28 28),(R Z1290 u28 28)⟩,(R u7 Z1976 7),Z2677⟩,⟨⟨(R u7 Z704 7),Z3752,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1480 u125 125),Z2152,Z2815⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3210 u122 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u91 Z942 91),Z3931,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1710,Z2336⟩,⟨⟨Z440,Z3427,Z440,Z440⟩,⟨(R u7 Z1130 7),Z4012,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1849,(R u112 Z2484 112)⟩,⟨⟨Z599,Z3618,Z599,Z599⟩,⟨(R Z1320 u122 122),Z4121,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2017,Z2693⟩,⟨⟨(R u32 Z745 32),Z3811,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1499,(R Z2192 u44 44),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2893,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z3866,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1544 32),(R u112 Z2254 112)⟩,⟨⟨(R u71 Z301 71),(R u112 Z3296 112),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,Z3956,Z1001,Z1001⟩,Z1751,(R u112 Z2371 112)⟩,⟨⟨Z481,Z3488,Z481,Z481⟩,⟨Z1186,Z4038,Z1186,Z1186⟩,(R u6 Z1912 6),Z2583⟩,⟨⟨(R u6 Z642 6),Z3658,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1415,Z4154,Z1415,Z1415⟩,(R u57 Z2080 57),Z2767⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z2944 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z873,Z3895,Z873,Z873⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2273⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3331,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z3976,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1789,(R u112 Z2411 112)⟩,⟨⟨Z528,Z3519,Z528,Z528⟩,⟨(R u121 Z1249 121),(R Z4060 u60 60),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1949 70),Z2626⟩,⟨⟨(R u70 Z677 70),Z3715,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1457,Z2126,Z2791⟩⟩,⟨⟨⟨Z162,(R (R (R Z3181 u58 58) u61 61) u64 64),Z162,Z162⟩,⟨Z911,Z3915,Z911,Z911⟩,(R u65 Z1684 65),Z2313⟩,⟨⟨(R u65 Z408 65),Z3384,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1102 70),Z3996,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1831,(R u112 Z2464 112)⟩,⟨⟨Z574,Z3589,Z574,Z574⟩,⟨(R Z1294 u58 58),Z4106,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1988 71),Z2681⟩,⟨⟨(R u71 Z717 71),Z3775,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1484 32),Z2161,(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z963,Z3935,Z963,Z963⟩,Z1722,Z2348⟩,⟨⟨Z450,Z3436,Z450,Z450⟩,⟨(R u71 Z1144 71),Z4016,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1863,(R u57 Z2490 57)⟩,⟨⟨Z609,Z3623,Z609,Z609⟩,⟨(R u91 Z1351 91),Z4126,(R u91 Z1351 91),(R u91 Z1351 91)⟩,Z2038,Z2697⟩,⟨⟨(R u112 Z769 112),Z3824,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1513,(R Z2196 u59 59),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2902,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z845,Z3875,Z845,Z845⟩,(R u91 Z1572 91),Z2258⟩,⟨⟨(R u71 Z309 71),(R u112 Z3304 112),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1025 u5 5),Z3960,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1760,Z2382⟩,⟨⟨(R Z500 u27 27),Z3498,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R Z1210 u96 96),Z4044,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u6 Z1920 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3665,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1427 u96 96),(R Z4162 u60 60),(R Z1427 u96 96),(R Z1427 u96 96)⟩,(R u121 Z2096 121),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3097,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z880,Z3899,Z880,Z880⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2285⟩,⟨⟨(R u1 Z370 1),Z3339,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z3980,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1798,(R u112 Z2415 112)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3540,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4079,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z1958,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z688 7),Z3721,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1465,(R (R Z2141 u44 44) u58 58),Z2796⟩⟩,⟨⟨⟨Z189,Z3199,Z189,Z189⟩,⟨(R u91 Z926 91),Z3919,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1695,(R Z2323 u125 125)⟩,⟨⟨Z417,Z3390,Z417,Z417⟩,⟨(R u7 Z1116 7),Z4002,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1837,(R u112 Z2469 112)⟩,⟨⟨Z578,Z3596,Z578,Z578⟩,⟨Z1300,Z4111,Z1300,Z1300⟩,(R u71 Z1997 71),Z2685⟩,⟨⟨(R u71 Z726 71),Z3782,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1488,(R Z2167 u122 122),(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3237 u59 59) u61 61),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z976 u28 28) u52 52),Z3940,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1730,(R u112 Z2357 112)⟩,⟨⟨Z457,Z3443,Z457,Z457⟩,⟨(R u71 Z1152 71),Z4022,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1880,(R u57 Z2503 57)⟩,⟨⟨Z616,Z3632,Z616,Z616⟩,⟨(R u91 Z1365 91),Z4131,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u112 Z2048 112),(R u117 Z2730 117)⟩,⟨⟨Z792,Z3828,Z792,Z792⟩,Z1525,Z2209,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2908,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z856,Z3879,Z856,Z856⟩,(R u91 Z1578 91),(R u112 Z2262 112)⟩,⟨⟨(R u71 Z313 71),Z3318,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u117 Z1037 117),Z3966,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1774,Z2396⟩,⟨⟨(R u91 Z506 91),Z3505,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1216,Z4049,Z1216,Z1216⟩,(R u6 Z1925 6),Z2606⟩,⟨⟨(R u70 Z661 70),Z3690,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1445,(R Z4166 u60 60),Z1445,Z1445⟩,(R u121 Z2104 121),(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3101 u122 122) u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z889,Z3903,Z889,Z889⟩,(R u1 Z1653 1),(R Z2301 u61 61)⟩,⟨⟨(R u1 Z385 1),Z3357,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1086 70),Z3984,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1821 u44 44),Z2420⟩,⟨⟨Z554,Z3557,Z554,Z554⟩,⟨Z1269,Z4084,Z1269,Z1269⟩,(R u7 Z1968 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3739,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1476 u125 125),Z2145,Z2811⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3206 u122 122) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u91 Z933 91),Z3925,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1701,(R Z2328 u125 125)⟩,⟨⟨Z431,Z3417,Z431,Z431⟩,⟨(R u7 Z1124 7),Z4008,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1842,(R u112 Z2475 112)⟩,⟨⟨Z584,Z3614,Z584,Z584⟩,⟨Z1312,Z4116,Z1312,Z1312⟩,(R u71 Z2003 71),Z2689⟩,⟨⟨(R u71 Z732 71),Z3787,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1493 32),Z2181,Z2840⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3259 u123 123) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z987,Z3944,Z987,Z987⟩,Z1741,Z2361⟩,⟨⟨Z466,Z3462,Z466,Z466⟩,⟨Z1158,Z4028,Z1158,Z1158⟩,(R u117 Z1886 117),Z2551⟩,⟨⟨Z625,Z3642,Z625,Z625⟩,⟨(R (R u91 Z1373 91) u123 123),(R Z4137 u60 60),(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,Z2060,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u1 Z802 1),Z3833,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1530 u96 96),(R Z2219 u123 123),(R Z2883 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2888,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z821 65),Z3841,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1537 32),Z2251⟩,⟨⟨(R u7 Z296 7),Z3292,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z995,Z3951,Z995,Z995⟩,Z1746,(R u112 Z2367 112)⟩,⟨⟨Z473,Z3470,Z473,Z473⟩,⟨Z1176,Z4034,Z1176,Z1176⟩,(R Z1900 u69 69),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u6 Z635 6),Z3653,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u91 Z1409 91),(R Z4150 u60 60),(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u57 Z2074 57),Z2764⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z868,Z3884,Z868,Z868⟩,(R u32 Z1595 32),(R u112 Z2267 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3323,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u117 Z1048 117),(R Z3973 u60 60),(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1783,(R Z2406 u48 48)⟩,⟨⟨(R u91 Z519 91),Z3514,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u57 Z1235 57),Z4056,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1944 70),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z673 70),Z3710,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1454 u61 61),Z2117,(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3178,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z898,Z3908,Z898,Z898⟩,(R u65 Z1675 65),Z2307⟩,⟨⟨(R u65 Z402 65),Z3378,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1097 70),Z3993,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1826,Z2427⟩,⟨⟨Z565,Z3568,Z565,Z565⟩,⟨(R (R Z1291 u28 28) u58 58),Z4102,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u7 Z1977 7),Z2678⟩,⟨⟨(R u7 Z706 7),Z3756,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,Z2154,Z2823⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3211,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z947,Z3932,Z947,Z947⟩,Z1715,Z2337⟩,⟨⟨Z442,Z3432,Z442,Z442⟩,⟨Z1132,Z4013,Z1132,Z1132⟩,Z1850,(R u112 Z2485 112)⟩,⟨⟨(R Z601 u5 5),Z3619,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1321 u122 122),Z4122,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2023,Z2694⟩,⟨⟨(R u32 Z751 32),Z3816,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1500,(R (R Z2193 u44 44) u59 59),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2896,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z832 65),Z3868,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1549,(R u112 Z2255 112)⟩,⟨⟨(R u71 Z302 71),(R u112 Z3298 112),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,Z3957,Z1002,Z1002⟩,Z1752,Z2372⟩,⟨⟨Z487,Z3489,Z487,Z487⟩,⟨Z1190,Z4039,Z1190,Z1190⟩,(R u6 Z1914 6),Z2586⟩,⟨⟨(R u6 Z644 6),Z3660,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1416,(R Z4155 u60 60),Z1416,Z1416⟩,(R u57 Z2081 57),Z2768⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z875,Z3896,Z875,Z875⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2276⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3333,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z3977,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1794,(R u112 Z2412 112)⟩,⟨⟨Z529,Z3521,Z529,Z529⟩,⟨(R u121 Z1251 121),Z4061,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1950 70),Z2627⟩,⟨⟨(R u70 Z679 70),Z3716,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1459,Z2135,Z2792⟩⟩,⟨⟨⟨Z163,(R (R Z3183 u58 58) u61 61),Z163,Z163⟩,⟨(R Z919 u27 27),Z3916,(R Z919 u27 27),(R Z919 u27 27)⟩,(R Z1687 u113 113),Z2315⟩,⟨⟨(R u65 Z409 65),Z3385,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1103 70),Z3997,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1832,(R u112 Z2466 112)⟩,⟨⟨Z575,Z3591,Z575,Z575⟩,⟨(R (R Z1295 u28 28) u58 58),Z4107,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u71 Z1991 71),Z2682⟩,⟨⟨(R u71 Z720 71),Z3776,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1485 32),(R Z2164 u122 122),(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z972 u28 28),Z3936,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1724,(R Z2351 u48 48)⟩,⟨⟨Z451,Z3437,Z451,Z451⟩,⟨(R u71 Z1146 71),Z4018,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1875 u5 5) u53 53),(R u57 Z2496 57)⟩,⟨⟨Z610,Z3625,Z610,Z610⟩,⟨(R u91 Z1353 91),Z4128,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u112 Z2042 112),Z2698⟩,⟨⟨(R u112 Z772 112),Z3825,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1514,Z2198,Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2903,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z847,Z3876,Z847,Z847⟩,(R u91 Z1573 91),Z2259⟩,⟨⟨(R u71 Z310 71),(R u112 Z3307 112),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3961,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1763,Z2393⟩,⟨⟨Z501,Z3500,Z501,Z501⟩,⟨(R Z1213 u96 96),(R Z4045 u60 60),(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u6 Z1921 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z651 6),Z3670,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1428,Z4163,Z1428,Z1428⟩,(R u121 Z2098 121),(R Z2778 u53 53)⟩⟩,⟨⟨⟨Z88,Z3098,Z88,Z88⟩,⟨Z882,Z3900,Z882,Z882⟩,Z1640,Z2289⟩,⟨⟨(R u1 Z373 1),Z3341,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z3981,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1799,(R u112 Z2416 112)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3545,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4080,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u7 Z1962 7),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3722,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1466,(R Z2142 u58 58),Z2797⟩⟩,⟨⟨⟨Z190,Z3200,Z190,Z190⟩,⟨Z928,Z3920,Z928,Z928⟩,Z1696,(R Z2325 u125 125)⟩,⟨⟨Z421,Z3405,Z421,Z421⟩,⟨(R u7 Z1118 7),Z4003,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1839,(R u112 Z2471 112)⟩,⟨⟨Z579,Z3602,Z579,Z579⟩,⟨Z1306,Z4112,Z1306,Z1306⟩,(R u71 Z1999 71),Z2686⟩,⟨⟨(R u71 Z727 71),Z3783,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1490,(R Z2168 u122 122),Z2837⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3246,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z977 u28 28) u52 52),Z3941,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1731,(R u112 Z2358 112)⟩,⟨⟨Z459,Z3445,Z459,Z459⟩,⟨(R u71 Z1153 71),Z4023,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u117 Z1881 117),Z2541⟩,⟨⟨Z618,Z3633,Z618,Z618⟩,⟨(R (R u91 Z1370 91) u123 123),Z4133,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,Z2049,(R u117 Z2736 117)⟩,⟨⟨(R u1 Z795 1),Z3829,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1526,Z2211,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2909,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z858,Z3880,Z858,Z858⟩,(R u91 Z1579 91),Z2263⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3319,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u117 Z1039 117),Z3967,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1775,Z2398⟩,⟨⟨Z507,Z3508,Z507,Z507⟩,⟨(R u57 Z1223 57),Z4051,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1935 70),Z2607⟩,⟨⟨(R u70 Z664 70),Z3691,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1450 u61 61),Z4167,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u121 Z2106 121),(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3102 u122 122) u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z892,Z3904,Z892,Z892⟩,(R u1 Z1655 1),(R Z2302 u61 61)⟩,⟨⟨(R u1 Z386 1),Z3372,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1089 70),Z3987,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1822 u52 52),Z2421⟩,⟨⟨Z555,Z3559,Z555,Z555⟩,⟨Z1274,Z4086,Z1274,Z1274⟩,(R u7 Z1971 7),Z2674⟩,⟨⟨(R u7 Z700 7),Z3742,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1477 u125 125),Z2147,Z2812⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3207 u122 122) u125 125),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u91 Z935 91),Z3926,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1704,Z2329⟩,⟨⟨Z433,Z3422,Z433,Z433⟩,⟨(R u7 Z1126 7),(R Z4009 u60 60),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1846,(R u112 Z2477 112)⟩,⟨⟨Z590,Z3615,Z590,Z590⟩,⟨(R Z1317 u122 122),Z4117,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2004 71),Z2690⟩,⟨⟨Z735,Z3789,Z735,Z735⟩,(R u32 Z1494 32),Z2183,Z2841⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3260 u123 123) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z988,Z3945,Z988,Z988⟩,Z1742,Z2362⟩,⟨⟨Z468,Z3463,Z468,Z468⟩,⟨Z1163,(R Z4029 u60 60),Z1163,Z1163⟩,Z1889,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z627 u69 69),Z3644,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4138,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,Z2064,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u1 Z804 1),Z3835,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1531 u96 96),(R Z2220 u123 123),(R (R Z2884 u52 52) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2890,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z824 65),Z3854,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1538 32),Z2252⟩,⟨⟨(R u7 Z297 7),(R u112 Z3293 112),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z998,Z3952,Z998,Z998⟩,Z1748,(R u112 Z2368 112)⟩,⟨⟨Z474,Z3471,Z474,Z474⟩,⟨(R u32 Z1178 32),Z4036,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1905,Z2579⟩,⟨⟨(R u6 Z638 6),Z3654,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u91 Z1410 91),Z4151,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u57 Z2076 57),Z2765⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z870,Z3885,Z870,Z870⟩,(R u32 Z1601 32),(R u112 Z2268 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3324,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),(R Z3974 u60 60),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1784,(R u112 Z2409 112)⟩,⟨⟨Z522,Z3515,Z522,Z522⟩,⟨(R Z1237 u27 27),Z4057,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u70 Z1946 70),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z674 70),Z3712,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1455,Z2122,(R u117 Z2788 117)⟩⟩,⟨⟨⟨Z141,(R (R (R Z3179 u58 58) u61 61) u64 64),Z141,Z141⟩,⟨Z902,Z3911,Z902,Z902⟩,(R u65 Z1679 65),Z2309⟩,⟨⟨(R u65 Z403 65),Z3380,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1099 70),Z3994,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1827,Z2434⟩,⟨⟨Z569,Z3569,Z569,Z569⟩,⟨(R (R Z1292 u28 28) u58 58),Z4103,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u7 Z1978 7),Z2679⟩,⟨⟨Z709,Z3757,Z709,Z709⟩,(R u32 Z1482 32),Z2156,Z2824⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3231,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,(R Z3933 u60 60),Z951,Z951⟩,Z1716,Z2339⟩,⟨⟨Z443,Z3433,Z443,Z443⟩,⟨(R u71 Z1139 71),Z4014,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1851,(R u112 Z2486 112)⟩,⟨⟨(R Z602 u5 5),Z3620,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u91 Z1349 91),Z4123,(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R Z2033 u48 48),Z2695⟩,⟨⟨(R Z761 u48 48),Z3817,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1506,(R (R Z2194 u44 44) u59 59),(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2897,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z835 65),Z3873,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1560 u27 27),(R u112 Z2256 112)⟩,⟨⟨(R u71 Z303 71),Z3301,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z3958,Z1003,Z1003⟩,Z1754,Z2374⟩,⟨⟨(R Z495 u27 27),Z3491,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1196,Z4041,Z1196,Z1196⟩,(R u6 Z1915 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3661,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1417,Z4156,Z1417,Z1417⟩,(R u57 Z2083 57),Z2770⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3095,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z876,Z3897,Z876,Z876⟩,(R (R u32 Z1611 32) u64 64),Z2280⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3335,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z3978,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1795,(R u112 Z2413 112)⟩,⟨⟨Z532,Z3522,Z532,Z532⟩,⟨(R u121 Z1252 121),Z4062,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1951 70),Z2630⟩,⟨⟨Z682,Z3718,Z682,Z682⟩,Z1460,(R (R Z2138 u44 44) u58 58),Z2793⟩⟩,⟨⟨⟨Z187,(R (R Z3184 u58 58) u64 64),Z187,Z187⟩,⟨(R Z924 u27 27),Z3917,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1693,Z2317⟩,⟨⟨(R u65 Z411 65),Z3386,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1105,Z3998,Z1105,Z1105⟩,Z1833,(R u112 Z2467 112)⟩,⟨⟨Z576,Z3593,Z576,Z576⟩,⟨Z1296,Z4109,Z1296,Z1296⟩,(R u71 Z1993 71),Z2683⟩,⟨⟨(R u71 Z721 71),Z3778,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1486,Z2165,(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3235 u61 61) u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z973 u28 28) u52 52),Z3937,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1725,(R Z2353 u48 48)⟩,⟨⟨Z453,Z3439,Z453,Z453⟩,⟨(R u71 Z1148 71),Z4020,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1876 u5 5) u53 53),(R u57 Z2497 57)⟩,⟨⟨Z612,Z3627,Z612,Z612⟩,⟨(R u91 Z1354 91),(R Z4129 u60 60),(R u91 Z1354 91),(R u91 Z1354 91)⟩,Z2043,Z2699⟩,⟨⟨(R u112 Z778 112),Z3826,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1516,Z2200,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2906,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z849,Z3877,Z849,Z849⟩,Z1575,(R u112 Z2260 112)⟩,⟨⟨(R u71 Z311 71),(R Z3312 u96 96),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u117 Z1034 117),Z3962,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1768,Z2394⟩,⟨⟨(R u91 Z503 91),Z3501,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R Z1214 u96 96),Z4046,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u6 Z1923 6),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z653 6),Z3683,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1431,Z4164,Z1431,Z1431⟩,(R u121 Z2100 121),(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3099 u122 122) u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z884,Z3901,Z884,Z884⟩,(R u1 Z1644 1),(R Z2297 u61 61)⟩,⟨⟨(R u1 Z376 1),Z3351,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),Z3982,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1800,(R u112 Z2418 112)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3546,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R u121 Z1260 121),Z4081,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1965 7),(R Z2643 u113 113)⟩,⟨⟨(R u7 Z694 7),Z3733,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1468,(R (R Z2143 u44 44) u58 58),Z2805⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3204,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u91 Z929 91),Z3921,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1698,(R Z2326 u125 125)⟩,⟨⟨Z424,Z3408,Z424,Z424⟩,⟨(R u7 Z1120 7),Z4004,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1840,(R u112 Z2472 112)⟩,⟨⟨Z580,Z3611,Z580,Z580⟩,⟨Z1307,Z4113,Z1307,Z1307⟩,(R u71 Z2000 71),Z2687⟩,⟨⟨(R u71 Z729 71),Z3784,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1491,(R Z2169 u122 122),Z2838⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3257,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z981,Z3942,Z981,Z981⟩,Z1733,(R u112 Z2359 112)⟩,⟨⟨Z460,Z3446,Z460,Z460⟩,⟨(R u71 Z1155 71),Z4025,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1883,Z2547⟩,⟨⟨Z619,Z3635,Z619,Z619⟩,⟨(R (R u91 Z1371 91) u123 123),Z4134,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u112 Z2051 112),(R u117 Z2742 117)⟩,⟨⟨(R u1 Z798 1),Z3830,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1528 u96 96),Z2214,(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2910,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z860,Z3881,Z860,Z860⟩,(R Z1584 u96 96),Z2264⟩,⟨⟨Z315,Z3320,Z315,Z315⟩,⟨Z1041,Z3968,Z1041,Z1041⟩,Z1777,Z2399⟩,⟨⟨(R u91 Z510 91),Z3509,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u57 Z1225 57),Z4052,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1938 70),Z2613⟩,⟨⟨(R u70 Z667 70),Z3696,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1451 u61 61),(R u121 Z2107 121),(R u117 Z2784 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3103 u123 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z894,Z3905,Z894,Z894⟩,Z1661,Z2303⟩,⟨⟨Z391,Z3373,Z391,Z391⟩,⟨(R u70 Z1091 70),Z3988,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1823 u44 44) u52 52),Z2422⟩,⟨⟨Z556,Z3563,Z556,Z556⟩,⟨Z1275,(R Z4087 u60 60),Z1275,Z1275⟩,(R u7 Z1973 7),Z2675⟩,⟨⟨(R u7 Z701 7),Z3746,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1478 u125 125),Z2148,Z2813⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3208 u125 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z937,Z3927,Z937,Z937⟩,Z1705,Z2334⟩,⟨⟨Z434,Z3424,Z434,Z434⟩,⟨(R u7 Z1127 7),(R Z4010 u60 60),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1847,(R u112 Z2482 112)⟩,⟨⟨Z593,Z3616,Z593,Z593⟩,⟨(R Z1318 u122 122),Z4119,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2005,Z2691⟩,⟨⟨Z739,Z3791,Z739,Z739⟩,(R u32 Z1496 32),Z2188,(R u117 Z2843 117)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3262 u123 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z990,Z3946,Z990,Z990⟩,Z1743,Z2363⟩,⟨⟨Z469,Z3465,Z469,Z469⟩,⟨(R u32 Z1168 32),Z4030,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u117 Z1890 117),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z628 u69 69),Z3645,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u91 Z1403 91),Z4139,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u57 Z2067 57),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u1 Z806 1),Z3837,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1533 u96 96),(R Z2221 u123 123),(R (R Z2885 u52 52) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471313 ok2471313)
