import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304358969585) (lf 155653) (lf 155653)) (node (lf 801734203301724323) (lf 11275395112) (lf 801734203301724323) (lf 801734203301724323)) (lf 103916399665325) (lf 1558297154224275482)) (node (node (lf 385031) (lf 3293473) (lf 385031) (lf 385031)) (node (lf 8560118009301034123428) (lf 138548666662936) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 193520355377184)) (node (node (lf 7822230220957683957892) (lf 3162443) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226791) (lf 139652607492186) (lf 12819226791) (lf 12819226791)) (lf 7315497035) (lf 15906726093)) (node (node (lf 1286173) (lf 3408249) (lf 1286173) (lf 1286173)) (lf 1396149973103820822) (lf 14698586323) (lf 141303419314353))) (node (node (node (lf 1597603) (lf 3293443) (lf 1597603) (lf 1597603)) (node (lf 12148088997) (lf 1917063) (lf 12148088997) (lf 12148088997)) (lf 8523341883) (lf 990912328639266970)) (node (node (lf 1187857) (lf 3162411) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 116560312827956) (lf 129205167055019) (lf 129205167055019)) (lf 954875284410613892) (lf 61029808365607)) (node (node (lf 963857191810515078) (lf 3359063) (lf 963857191810515078) (lf 963857191810515078)) (lf 16174686383) (lf 1695823) (lf 69826572574799)) (node (node (lf 14832607389) (lf 3408255) (lf 14832607389) (lf 14832607389)) (lf 12416622745) (lf 186922681532436) (lf 25233924152))) (node (node (node (lf 1122439) (lf 3260685) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 12483436602) (lf 127005338443943) (lf 127005338443943)) (lf 17248542909) (lf 6376087631)) (node (node (lf 10134659219) (lf 3359031) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 136351925076026) (lf 7315234853) (lf 7315234853)) (lf 963883583311200390) (lf 1071984270166769830)) (node (node (lf 119307280507017) (lf 3490145) (lf 119307280507017) (lf 119307280507017)) (lf 12148170899) (lf 14966972619) (lf 140203773485287)) (node (node (lf 14966595743) (lf 11275378728) (lf 14966595743) (lf 14966595743)) (lf 11584834534455804051482) (lf 52232641470535) (lf 25502392380))) (node (node (node (lf 368669) (lf 3227927) (lf 368669) (lf 368669)) (node (lf 10920724719606218145800) (lf 16644186232) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 855787295642878112) (lf 140202699612375)) (node (node (lf 46732801155093) (lf 3350935) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 131955623329876) (lf 3288719399) (lf 3288719399)) (lf 113813212455107) (lf 131407411765419)) (node (node (lf 50031738707987) (lf 3285391) (lf 50031738707987) (lf 50031738707987)) (lf 103915996995749) (lf 132505178595533) (lf 62129856716849)) (node (node (lf 725166411895472272) (lf 1917061) (lf 725166411895472272) (lf 725166411895472272)) (lf 1548349) (lf 972895731106496662) (lf 210015244501054)))) (node (node (node (node (lf 286739) (lf 17249050873) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 12483354682) (lf 29140078338083) (lf 29140078338083)) (lf 139100906021021) (lf 122610379350227)) (node (node (lf 647215) (lf 3457315) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 11274879016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14161633475) (lf 1594330349826490402)) (node (node (lf 2080579607) (lf 3342667) (lf 2080579607) (lf 2080579607)) (node (lf 1450033) (lf 138553901154406) (lf 1450033) (lf 1450033)) (lf 12249124497688531386436) (lf 16980517101)) (node (node (lf 2214830101) (lf 3506553) (lf 2214830101) (lf 2214830101)) (lf 1515577) (lf 14430134467) (lf 9445818464107209818288))) (node (node (node (lf 172037) (lf 3449251) (lf 172037) (lf 172037)) (node (lf 2751782947) (lf 16644104312) (lf 2751782947) (lf 2751782947)) (lf 8523341855) (lf 121510733455517)) (node (node (lf 663569) (lf 3309867) (lf 663569) (lf 663569)) (node (lf 1053944579064430763) (lf 15704948788) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 47834058006599) (lf 1612349146651181094)) (node (node (lf 18143619768329) (lf 3490135) (lf 18143619768329) (lf 18143619768329)) (lf 16174686377) (lf 7449747535) (lf 13503521126143398363182)) (node (node (lf 2214846487) (lf 3539327) (lf 2214846487) (lf 2214846487)) (lf 136901614280857) (lf 121510330785941) (lf 141303956185305))) (node (node (node (lf 1122313) (lf 3211535) (lf 1122313) (lf 1122313)) (node (lf 1035923583082487942) (lf 14228267092) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 12819243169) (lf 8523604055)) (node (node (lf 10403111059) (lf 3506487) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 14362001480) (lf 11611234469) (lf 11611234469)) (lf 44535120453701) (lf 15638257833)) (node (node (lf 119307280490633) (lf 3342691) (lf 119307280490633) (lf 119307280490633)) (lf 1482805) (lf 16040845519) (lf 140203773485231)) (node (node (lf 12819095703) (lf 12483338298) (lf 12819095703) (lf 12819095703)) (lf 103916399648939) (lf 12617996332616565440534) (lf 141304224522429))) (node (node (node (lf 1417361) (lf 3424537) (lf 1417361) (lf 1417361)) (node (lf 128104447402149) (lf 17046839422) (lf 128104447402149) (lf 128104447402149)) (lf 1153025970560958624) (lf 140202699579599)) (node (node (lf 99516071190675) (lf 3227973) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 119861129461846) (lf 4228243499) (lf 4228243499)) (lf 129206375243971) (lf 129758144315562)) (node (node (lf 102815008792731) (lf 3408241) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163571364) (lf 1728595) (lf 13577312605488510795824)) (node (node (lf 6644080675) (lf 16644087928) (lf 6644080675) (lf 6644080675)) (lf 68723570860077) (lf 119311441764505) (lf 141304358887615)))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 14228185172) (lf 95119098552483) (lf 95119098552483)) (lf 16980091053) (lf 121510733373595)) (node (node (lf 1695889) (lf 3309861) (lf 1695889) (lf 1695889)) (node (lf 1342097980676988962) (lf 126455112319016) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 46734412128323) (lf 15906414757)) (node (node (lf 5838725143) (lf 3195219) (lf 5838725143) (lf 5838725143)) (node (lf 11215841098488869093392) (lf 16913350780) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15906480331) (lf 139104396091565)) (node (node (lf 10537361557) (lf 3391869) (lf 10537361557) (lf 10537361557)) (lf 3825541145) (lf 8043744303020015894674) (lf 811059))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 6912548903) (lf 17046757502) (lf 6912548903) (lf 6912548903)) (lf 17114325179) (lf 139103053717661)) (node (node (lf 1712273) (lf 3260721) (lf 1712273) (lf 1712273)) (node (lf 3288703019) (lf 139650057355316) (lf 3288703019) (lf 3288703019)) (lf 56630687948871) (lf 131407277777095)) (node (node (lf 10330428900450345598996) (lf 3440987) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3959857203) (lf 6375989319) (lf 140203907735787)) (node (node (lf 4228112411) (lf 1106053) (lf 4228112411) (lf 4228112411)) (lf 136901614182553) (lf 119311307415701) (lf 140754200363224))) (node (node (node (lf 79791760605864921497911300) (lf 3326223) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 14630920282) (lf 22542605918217) (lf 22542605918217)) (lf 12685090977) (lf 52232909938767)) (node (node (lf 14161240211) (lf 3440955) (lf 14161240211) (lf 14161240211)) (node (lf 12685025453) (lf 16107044936) (lf 12685025453) (lf 12685025453)) (lf 12101424440460528091144) (lf 16712081641)) (node (node (lf 7969714099905612644488) (lf 3457383) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661720085) (lf 5436465225) (lf 9372026984762366017710)) (node (node (lf 1318945) (lf 14228168788) (lf 1318945) (lf 1318945)) (lf 105015911276699) (lf 12617996332616565440534) (lf 140754468700348))) (node (node (node (lf 1679493) (lf 3162395) (lf 1679493) (lf 1679493)) (node (lf 128105521160359) (lf 10201137176) (lf 128105521160359) (lf 128105521160359)) (lf 5033730115) (lf 1144036915530088606)) (node (node (lf 117110136283283) (lf 3227975) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 136353804124246) (lf 7449600047) (lf 7449600047)) (lf 129207314800843) (lf 68727060930605)) (node (node (lf 120409073885339) (lf 3506545) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163456660) (lf 5704933395) (lf 141303419363561)) (node (node (lf 6644129827) (lf 17046741118) (lf 6644129827) (lf 6644129827)) (lf 11658617006051033448476) (lf 119311374647448) (lf 140754603065534)))) (node (node (node (node (lf 1335431) (lf 3227907) (lf 1335431) (lf 1335431)) (node (lf 11611185315) (lf 14630838362) (lf 11611185315) (lf 11611185315)) (lf 9298010295745849426076) (lf 120410684874907)) (node (node (lf 1433759) (lf 3424553) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 138549740404776) (lf 129204227498147) (lf 129204227498147)) (lf 117111747289283) (lf 15839297700)) (node (node (lf 118208171532435) (lf 3424597) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702701) (lf 139654083887216) (lf 11879702701) (lf 11879702701)) (lf 14832738501) (lf 1957999)) (node (node (lf 12684894365) (lf 3506557) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 1531270608053633044) (lf 1720498))) (node (node (node (lf 73735) (lf 3293449) (lf 73735) (lf 73735)) (node (lf 6912598055) (lf 11275477032) (lf 6912598055) (lf 6912598055)) (lf 140200551866527) (lf 1135028616763637916)) (node (node (lf 5570207763) (lf 3424565) (lf 5570207763) (lf 5570207763)) (node (lf 3288703013) (lf 119859250413626) (lf 3288703013) (lf 3288703013)) (lf 118211393151171) (lf 130857454854342)) (node (node (lf 88520954929301) (lf 3375457) (lf 88520954929301) (lf 88520954929301)) (lf 417827) (lf 14027448519) (lf 132507192058063)) (node (node (lf 6375858207) (lf 1187973) (lf 6375858207) (lf 6375858207)) (lf 34638710399003) (lf 972894631594852500) (lf 1153058409375531192))) (node (node (node (lf 368657) (lf 3227925) (lf 368657) (lf 368657)) (node (lf 89462576903014139050622984) (lf 1917073) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 17248526497) (lf 69825364418639)) (node (node (lf 46730922074131) (lf 3277117) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906349229) (lf 117661971955796) (lf 15906349229) (lf 15906349229)) (lf 1663051) (lf 1117024664621465768)) (node (node (lf 7969822190145161560200) (lf 3195245) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363446580124630417428) (lf 62127843418185) (lf 9372022478413690945710)) (node (node (lf 10625473221738958618640) (lf 14630821978) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 855787295844221082) (lf 119311441649815) (lf 2089087))) (node (node (node (lf 918828892453732484) (lf 3178785) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447385737) (lf 126454038577176) (lf 128104447385737) (lf 128104447385737)) (lf 5570617411) (lf 23623090256)) (node (node (lf 117110136348821) (lf 3424585) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 15705260122) (lf 16040468655) (lf 16040468655)) (lf 1053962173398221003) (lf 139104396091627)) (node (node (lf 120409073868947) (lf 3506547) (lf 120409073868947) (lf 120409073868947)) (lf 4228276247) (lf 6107586627) (lf 141303419363505)) (node (node (lf 12013838499) (lf 1187975) (lf 12013838499) (lf 12013838499)) (lf 12685107381) (lf 1794139) (lf 140203706269886))))) (node (node (node (node (node (lf 286725) (lf 17249067257) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 12080021511) (lf 1351717) (lf 1351717)) (lf 103916399665309) (lf 1558297154224209946)) (node (node (lf 647175) (lf 3326241) (lf 647175) (lf 647175)) (node (lf 8560081976655523119240) (lf 139648178307096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14161584323) (lf 23622975520)) (node (node (lf 7822230220957885309060) (lf 3195211) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452263) (lf 15705358438) (lf 16040452263) (lf 16040452263)) (lf 5436448837) (lf 15906726061)) (node (node (lf 2214830107) (lf 3424633) (lf 2214830107) (lf 2214830107)) (lf 1396146674166186006) (lf 14295916739) (lf 9445818464107210014928))) (node (node (node (lf 873787397950718084) (lf 3326211) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12148121765) (lf 16107044871) (lf 12148121765) (lf 12148121765)) (lf 69823216705583) (lf 999919527894007962)) (node (node (lf 139273) (lf 3195179) (lf 139273) (lf 139273)) (node (lf 129205167022243) (lf 117659824472116) (lf 129205167022243) (lf 129205167022243)) (lf 1630279) (lf 56631493189671)) (node (node (lf 1253401) (lf 3408215) (lf 1253401) (lf 1253401)) (lf 11879686313) (lf 5436465227) (lf 69826572574767)) (node (node (lf 8117414157133615939732) (lf 3441023) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622837) (lf 121510599237843) (lf 25233924152))) (node (node (node (lf 1237127) (lf 3293453) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 589841) (lf 127005338427555) (lf 127005338427555)) (lf 12819308721) (lf 8523604059)) (node (node (lf 10403094675) (lf 3408183) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 138550948364346) (lf 7315365933) (lf 7315365933)) (lf 1035941177349128326) (lf 130857387475110)) (node (node (lf 119309428007063) (lf 3514795) (lf 119309428007063) (lf 119309428007063)) (lf 12550824099) (lf 16040714443) (lf 131407411994831)) (node (node (lf 10671579287) (lf 12080021509) (lf 10671579287) (lf 10671579287)) (lf 11584825526706189451290) (lf 47834326425623) (lf 208915598770236))) (node (node (node (lf 630813) (lf 3277079) (lf 630813) (lf 630813)) (node (lf 10920724719606218129416) (lf 16912449553) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1153025970829459632) (lf 122610245099679)) (node (node (lf 46732801187861) (lf 3547567) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 136353669906516) (lf 4228259887) (lf 4228259887)) (lf 120410416455883) (lf 130857723322570)) (node (node (lf 10404224882845128286226) (lf 3309935) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996995733) (lf 114912791199888) (lf 1657386792662171728)) (node (node (lf 1335331) (lf 16107044869) (lf 1335331) (lf 1335331)) (lf 33539064504365) (lf 999917878962077846) (lf 1720444884026638398)))) (node (node (node (node (lf 548883) (lf 17249050865) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 589831) (lf 29140078370853) (lf 29140078370853)) (lf 12685058221) (lf 122610379350219)) (node (node (lf 9961593105864873607174) (lf 3178789) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 116559507521576) (lf 1400875) (lf 1400875)) (lf 945866985711370435) (lf 15906709701)) (node (node (lf 47830836387863) (lf 3457357) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695688749) (lf 139653412798566) (lf 62125695688749) (lf 62125695688749)) (lf 14027432139) (lf 16175177933)) (node (node (lf 4093911069) (lf 3187075) (lf 4093911069) (lf 4093911069)) (lf 3825639465) (lf 14430134419) (lf 9445818464106941382832))) (node (node (node (lf 303109) (lf 3482023) (lf 303109) (lf 303109)) (node (lf 56627600613411) (lf 16912449543) (lf 56627600613411) (lf 56627600613411)) (lf 11732696719070832476190) (lf 139103053766861)) (node (node (lf 1187977) (lf 3457325) (lf 1187977) (lf 1187977)) (node (lf 1053944578930204834) (lf 131953475846196) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630151028807) (lf 1612345298024710182)) (node (node (lf 31338296188951) (lf 3539287) (lf 31338296188951) (lf 31338296188951)) (lf 8855234388183685070992) (lf 5302214727) (lf 13503584177088541343790)) (node (node (lf 4228128799) (lf 57349) (lf 4228128799) (lf 4228128799)) (lf 12416524441) (lf 117112149942421) (lf 141303956185273))) (node (node (node (lf 40134926082057) (lf 3244303) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035923583015338118) (lf 14362001425) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 17248542897) (lf 6376054815)) (node (node (lf 12013723795) (lf 3522871) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 14630469704) (lf 12684992683) (lf 12684992683)) (lf 40136939708425) (lf 136905372803303)) (node (node (lf 119309428007061) (lf 3359079) (lf 119309428007061) (lf 119309428007061)) (lf 33538661834773) (lf 8781650092566125297862) (lf 140203773452495)) (node (node (lf 14966579351) (lf 589829) (lf 14966579351) (lf 14966579351)) (lf 103916399648923) (lf 1540282755446358038) (lf 139104127525053))) (node (node (node (lf 1679505) (lf 3473689) (lf 1679505) (lf 1679505)) (node (lf 101716705222823) (lf 92369177608216) (lf 101716705222823) (lf 101716705222823)) (lf 1153024871049330848) (lf 140202699579551)) (node (node (lf 117108257235091) (lf 3342661) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468971) (lf 126458199326806) (lf 7449468971) (lf 7449468971)) (lf 129207314784459) (lf 130857655943338)) (node (node (lf 120407194837147) (lf 3441009) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163571348) (lf 5839167571) (lf 1657386792661942320)) (node (node (lf 2886000675) (lf 16912449541) (lf 2886000675) (lf 2886000675)) (lf 68723570860061) (lf 136903762043033) (lf 141304358756543)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 14362001415) (lf 99517145063587) (lf 99517145063587)) (lf 16980091037) (lf 122610245066955)) (node (node (lf 1302663) (lf 3227943) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 15704850472) (lf 102816082665643) (lf 102816082665643)) (lf 46734412161093) (lf 15839592644)) (node (node (lf 84023517438318590189256710) (lf 3227987) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11216124826914795126800) (lf 17047568510) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14027432133) (lf 16980484301)) (node (node (lf 12684861595) (lf 3416479) (lf 12684861595) (lf 12684861595)) (lf 8120639529) (lf 1744981) (lf 679987))) (node (node (node (lf 1351813) (lf 3178761) (lf 1351813) (lf 1351813)) (node (lf 3154436131) (lf 10200743953) (lf 3154436131) (lf 3154436131)) (lf 17114325167) (lf 1135028616763703500)) (node (node (lf 1204243) (lf 3309873) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 12482838586) (lf 3020251173) (lf 3020251173)) (lf 98530627489893313900199942) (lf 131407277777063)) (node (node (lf 10330428896601853558792) (lf 3490139) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3557187619) (lf 7449731143) (lf 132507192090831)) (node (node (lf 6375596059) (lf 139269) (lf 6375596059) (lf 6375596059)) (lf 1116994424494424216) (lf 121510330671253) (lf 140754200363192))) (node (node (node (lf 684626317392527492) (lf 3358995) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 31339370061863) (lf 15435874321) (lf 31339370061863) (lf 31339370061863)) (lf 17248526521) (lf 69825364451415)) (node (node (lf 7748434236364146507923) (lf 3522875) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906250925) (lf 16643981384) (lf 15906250925) (lf 15906250925)) (lf 1477220814650114056) (lf 16175145129)) (node (node (lf 7969822190145161576596) (lf 3506535) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 93089501971846011145191444) (lf 62127843434569) (lf 8855513644349823500462)) (node (node (lf 2214846493) (lf 14362001413) (lf 2214846493) (lf 2214846493)) (lf 105015911211163) (lf 122610110882003) (lf 1153060608667254972))) (node (node (node (lf 1417373) (lf 3195163) (lf 1417373) (lf 1417373)) (node (lf 101716705222821) (lf 116558433779736) (lf 101716705222821) (lf 101716705222821)) (lf 5570601027) (lf 1144036915530023070)) (node (node (lf 99516339658901) (lf 3342663) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 138552827412566) (lf 11879702699) (lf 11879702699)) (lf 129207314768067) (lf 1639371844329504812)) (node (node (lf 102815008776339) (lf 3359091) (lf 102815008776339) (lf 102815008776339)) (lf 4228325415) (lf 6107619411) (lf 132507192074449)) (node (node (lf 87650737709102135901454371) (lf 139271) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11658900734477227950124) (lf 1117012018962530456) (lf 140754602934462)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 12148056227) (lf 15435874311) (lf 12148056227) (lf 12148056227)) (lf 1564735) (lf 999920078253867210)) (node (node (lf 1695903) (lf 3457321) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 139649252048936) (lf 129205167038635) (lf 129205167038635)) (lf 13758931139) (lf 129757942939812)) (node (node (lf 711652314142883974) (lf 3473749) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132503030849709) (lf 138555109113976) (lf 132503030849709) (lf 132503030849709)) (lf 15906480325) (lf 69826572574823)) (node (node (lf 14832378013) (lf 3539325) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 186922681647124) (lf 2039929))) (node (node (node (lf 188423) (lf 3178765) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 12080021521) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1144019321196232862) (lf 1135028616360984732)) (node (node (lf 1812127763) (lf 3473717) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 126456320278586) (lf 4094042157) (lf 4094042157)) (lf 127007486173379) (lf 130857454854310)) (node (node (lf 101715094462613) (lf 3408225) (lf 101715094462613) (lf 101715094462613)) (lf 417811) (lf 14966989007) (lf 132507192058031)) (node (node (lf 10805829787) (lf 10200743941) (lf 10805829787) (lf 10805829787)) (lf 33539064487963) (lf 990909030104334484) (lf 2072701))) (node (node (node (lf 630801) (lf 3277077) (lf 630801) (lf 630801)) (node (lf 10920724719606218145828) (lf 16107044881) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 17248493745) (lf 69825364418591)) (node (node (lf 46732801122323) (lf 3309885) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709976289488486564) (lf 119860995244116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 50032947060803) (lf 131407546245323)) (node (node (lf 1269787) (lf 3309933) (lf 1269787) (lf 1269787)) (lf 11363464594523139899412) (lf 7583965261) (lf 1974385)) (node (node (lf 10805829789) (lf 15435874309) (lf 10805829789) (lf 10805829789)) (lf 855787295844155546) (lf 122609976533143) (lf 69826438225983))) (node (node (node (lf 253969) (lf 3211553) (lf 253969) (lf 253969)) (node (lf 128105521225897) (lf 15704719384) (lf 128105521225897) (lf 128105521225897)) (lf 6644359235) (lf 193520355377184)) (node (node (lf 6641530511650192507012) (lf 3457353) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 131956025983066) (lf 11745452199) (lf 11745452199)) (lf 1679437) (lf 132507057873101)) (node (node (lf 837756402579759250) (lf 3539315) (lf 837756402579759250) (lf 837756402579759250)) (lf 3422871575) (lf 6107586579) (lf 141303419347177)) (node (node (lf 11476983971) (lf 10200743943) (lf 11476983971) (lf 11476983971)) (lf 12685107373) (lf 52232909905947) (lf 141304359002361))))) (node (node (node (node (node (lf 548869) (lf 17249067249) (lf 548869) (lf 548869)) (node (lf 24741763391523) (lf 12080701492) (lf 24741763391523) (lf 24741763391523)) (lf 139100906021045) (lf 1558295504352788506)) (node (node (lf 385055) (lf 3359011) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 98967321215016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624729795) (lf 6913024067)) (node (node (lf 1237015) (lf 3244363) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 131956831289446) (lf 16040583343) (lf 16040583343)) (lf 7315529805) (lf 139104127639757)) (node (node (lf 1946378261) (lf 3449251) (lf 1946378261) (lf 1946378261)) (lf 1396149973103722518) (lf 14295916691) (lf 9445818464107210014896))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 16107233392) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705567) (lf 121510733455565)) (node (node (lf 270353) (lf 3244331) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 119858847760436) (lf 837765199746654370) (lf 837765199746654370)) (lf 47833655337027) (lf 61029808136231)) (node (node (lf 18143619768341) (lf 3424599) (lf 18143619768341) (lf 18143619768341)) (lf 132503030833321) (lf 5436465223) (lf 69826438291535)) (node (node (lf 1302559) (lf 3473791) (lf 1302559) (lf 1302559)) (lf 101716973658265) (lf 119311307530437) (lf 25233924152))) (node (node (node (lf 1368199) (lf 3326221) (lf 1368199) (lf 1368199)) (node (lf 783718705347707014) (lf 1187912) (lf 783718705347707014) (lf 783718705347707014)) (lf 12819308705) (lf 6376087583)) (node (node (lf 12013707411) (lf 3424567) (lf 12013707411) (lf 12013707411)) (node (lf 90673421238059478307651620) (lf 139650460008506) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1035945575395639430) (lf 16175145191)) (node (node (lf 88520954912905) (lf 3195235) (lf 88520954912905) (lf 88520954912905)) (lf 12550824083) (lf 14966972615) (lf 131407411994799)) (node (node (lf 12819095707) (lf 12080685108) (lf 12819095707) (lf 12819095707)) (lf 11584834533905444192282) (lf 52232641372183) (lf 208915598770236))) (node (node (node (lf 9887797121271134814212) (lf 3375385) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824421) (lf 16912621692) (lf 97318121824421) (lf 97318121824421)) (lf 1153025970829459616) (lf 140202699612367)) (node (node (lf 83418980732527781374738436) (lf 3178821) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 138552693194836) (lf 7449485359) (lf 7449485359)) (lf 129206509478091) (lf 130857723322538)) (node (node (lf 10404368998033204142098) (lf 3342703) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 99517816152213) (lf 131955422773392) (lf 1657386792662171696)) (node (node (lf 2617548835) (lf 16107217008) (lf 2617548835) (lf 2617548835)) (lf 33539064504349) (lf 999917328870719638) (lf 1720444884026638398)))) (node (node (node (node (lf 548899) (lf 17249018097) (lf 548899) (lf 548899)) (node (lf 10773096719422698307588) (lf 1105992) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 12685058205) (lf 122610379350171)) (node (node (lf 1302673) (lf 3195173) (lf 1302673) (lf 1302673)) (node (lf 25841543503907) (lf 117659019165736) (lf 25841543503907) (lf 25841543503907)) (lf 1613893) (lf 15906709669)) (node (node (lf 5838675991) (lf 3178833) (lf 5838675991) (lf 5838675991)) (node (lf 62125695688745) (lf 16108044400) (lf 62125695688745) (lf 62125695688745)) (lf 13758980293) (lf 16175177901)) (node (node (lf 4093878293) (lf 3219847) (lf 4093878293) (lf 4093878293)) (lf 3825639449) (lf 14698569923) (lf 9445818463007429755056))) (node (node (node (lf 565253) (lf 3514795) (lf 565253) (lf 565253)) (node (lf 3154452519) (lf 16912539772) (lf 3154452519) (lf 3154452519)) (lf 12819325103) (lf 139103053766813)) (node (node (lf 1319057) (lf 3178801) (lf 1319057) (lf 1319057)) (node (lf 1053944579064422562) (lf 136351522422836) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687899719) (lf 1612349146650951718)) (node (node (lf 18143619751945) (lf 3359067) (lf 18143619751945) (lf 18143619751945)) (lf 1466419) (lf 6375989323) (lf 13503584176538181550126)) (node (node (lf 6375612447) (lf 1105925) (lf 6375612447) (lf 6375612447)) (lf 16711622825) (lf 121510599237829) (lf 141303956054201))) (node (node (node (lf 79790579942186610048679940) (lf 3260687) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 14362484822) (lf 1384489) (lf 1384489)) (lf 17248542881) (lf 8523604047)) (node (node (lf 14161207443) (lf 3359035) (lf 14161207443) (lf 14161207443)) (node (lf 15906218155) (lf 15435874376) (lf 15906218155) (lf 15906218155)) (lf 44535120453641) (lf 132506789404841)) (node (node (lf 119307817394313) (lf 3408231) (lf 119307817394313) (lf 119307817394313)) (lf 33538930286613) (lf 1712209) (lf 140203773452463)) (node (node (lf 14966841503) (lf 1089608) (lf 14966841503) (lf 14966841503)) (lf 103916399583387) (lf 1540278906820018198) (lf 140754468831452))) (node (node (node (lf 1286277) (lf 3490073) (lf 1286277) (lf 1286277)) (node (lf 97318121824393) (lf 98966247473176) (lf 97318121824393) (lf 97318121824393)) (lf 1597507) (lf 1144036915530088654)) (node (node (lf 99516339626131) (lf 3162439) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 15705227350) (lf 4228243495) (lf 4228243495)) (lf 120410416439491) (lf 1941613)) (node (node (lf 102814874558611) (lf 3457393) (lf 102814874558611) (lf 102814874558611)) (lf 828761849185206420) (lf 6107603027) (lf 1657386792527724592)) (node (node (lf 3422871587) (lf 16912523388) (lf 3422871587) (lf 3422871587)) (lf 68723570810925) (lf 136903762026649) (lf 140203773386943)))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 1597573) (lf 1597573)) (node (lf 11342749859) (lf 14362402902) (lf 11342749859) (lf 11342749859)) (lf 139100905971885) (lf 122610245066907)) (node (node (lf 1433735) (lf 3375401) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 131952670539816) (lf 129204361732267) (lf 129204361732267)) (lf 11953832472922519257092) (lf 15839592612)) (node (node (lf 118207768879251) (lf 3375445) (lf 118207768879251) (lf 118207768879251)) (node (lf 11216124826914660876304) (lf 136355548954736) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 14832771277) (lf 16980484269)) (node (node (lf 14832345243) (lf 3441021) (lf 14832345243) (lf 14832345243)) (lf 8120639513) (lf 46734814781461) (lf 203416228479026))) (node (node (node (lf 1613957) (lf 3211529) (lf 1613957) (lf 1613957)) (node (lf 56628003266595) (lf 10201735192) (lf 56628003266595) (lf 56628003266595)) (lf 17114325151) (lf 995415378645057692)) (node (node (lf 1543675923) (lf 3375413) (lf 1543675923) (lf 1543675923)) (node (lf 4094009387) (lf 116560715481146) (lf 4094009387) (lf 4094009387)) (lf 98531217785703672605851654) (lf 128108608413863)) (node (node (lf 10330428900450345598984) (lf 3162463) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3557187603) (lf 7449862223) (lf 132507192090799)) (node (node (lf 4228112407) (lf 1187845) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 990910679573217476) (lf 140754200232120))) (node (node (node (lf 756683911430455428) (lf 3178773) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786663433) (lf 15436226662) (lf 26940786663433) (lf 26940786663433)) (lf 12685025441) (lf 69825364451407)) (node (node (lf 1220629) (lf 3178813) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 16912449608) (lf 12684992677) (lf 12684992677)) (lf 1477224663142154248) (lf 16712016041)) (node (node (lf 7969822186296669536392) (lf 3539303) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363464596172608782372) (lf 7583965263) (lf 9372026984762365821102)) (node (node (lf 2214846489) (lf 14362386518) (lf 2214846489) (lf 2214846489)) (lf 102816351084699) (lf 122610110881991) (lf 139104060407996))) (node (node (node (lf 1679517) (lf 3244315) (lf 1679517) (lf 1679517)) (node (lf 128104984289445) (lf 117657945423896) (lf 128104984289445) (lf 128104984289445)) (lf 6644342851) (lf 1144036915261587614)) (node (node (lf 117108525703317) (lf 3375433) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 139652339056726) (lf 11879702695) (lf 11879702695)) (lf 981897982156300482) (lf 1639378441399271468)) (node (node (lf 120407194820755) (lf 3391859) (lf 120407194820755) (lf 120407194820755)) (lf 4228325399) (lf 5839151171) (lf 132507192074417)) (node (node (lf 11208532131) (lf 1187847) (lf 11208532131) (lf 11208532131)) (lf 11658900734477227950108) (lf 136354006220952) (lf 1153061708313116862)))) (node (node (node (node (lf 1335443) (lf 3260675) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 15436144742) (lf 99517413531813) (lf 99517413531813)) (lf 4228341807) (lf 999920078253867162)) (node (node (lf 1695919) (lf 3506473) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 102266661453876) (lf 102816082649251) (lf 102816082649251)) (lf 14295802051) (lf 1892455)) (node (node (lf 963853893275631750) (lf 3490133) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11879702697) (lf 139654620758136) (lf 11879702697) (lf 11879702697)) (lf 15906611405) (lf 62129856897103)) (node (node (lf 12684861589) (lf 3359103) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 1531270608053633044) (lf 3080313))) (node (node (node (lf 319495) (lf 3195149) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 12080783412) (lf 96218610196643) (lf 96218610196643)) (lf 12819341497) (lf 1826911)) (node (node (lf 5570224147) (lf 3506485) (lf 5570224147) (lf 5570224147)) (node (lf 7315267629) (lf 15704997946) (lf 7315267629) (lf 7315267629)) (lf 127008023044291) (lf 1071984270166769830)) (node (node (lf 119307280507029) (lf 3440993) (lf 119307280507029) (lf 119307280507029)) (lf 12550840499) (lf 16040730831) (lf 140203907735759)) (node (node (lf 10805829783) (lf 10201636888) (lf 10805829783) (lf 10805829783)) (lf 33539064422427) (lf 990910679573102740) (lf 25502392428))) (node (node (node (lf 237573) (lf 3162391) (lf 237573) (lf 237573)) (node (lf 10920688686960707141640) (lf 16107315312) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 17248493729) (lf 105785658223678075989245982)) (node (node (lf 29139004497941) (lf 3277119) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 126458065109076) (lf 1433647) (lf 1433647)) (lf 1486230763086635074) (lf 131407546245291)) (node (node (lf 50031738724379) (lf 3342701) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608667668) (lf 7583965257) (lf 62129856946257)) (node (node (lf 10805829785) (lf 15436128358) (lf 10805829785) (lf 10805829785)) (lf 846779546229620890) (lf 999917878962176198) (lf 210015244632158))) (node (node (node (lf 385041) (lf 3244321) (lf 385041) (lf 385041)) (node (lf 128104984289417) (lf 131951596797976) (lf 128104984289417) (lf 128104984289417)) (lf 6644392003) (lf 23623090208)) (node (node (lf 7822122132367603810436) (lf 3490121) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226795) (lf 136354072559706) (lf 12819226795) (lf 12819226795)) (lf 5436448843) (lf 132507057873069)) (node (node (lf 981871590655615122) (lf 3252619) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228177943) (lf 102157552558725185994768402) (lf 132507057856689)) (node (node (lf 12013854883) (lf 10201653272) (lf 12013854883) (lf 12013854883)) (lf 12685107357) (lf 1558297154224275530) (lf 141304359002353))))) (node (node (node (node (node (lf 548871) (lf 141304224751857) (lf 548871) (lf 548871)) (node (lf 29139809902627) (lf 12482723847) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021037) (lf 12765570287405265141786)) (node (node (lf 647199) (lf 3391779) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 102265856147496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14161600707) (lf 6913024035)) (node (node (lf 1677910035) (lf 3260747) (lf 1677910035) (lf 1677910035)) (node (lf 8781505959783715651750) (lf 136354877866086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497029) (lf 139104127639725)) (node (node (lf 4093878299) (lf 3473785) (lf 4093878299) (lf 4093878299)) (lf 1396149972701069334) (lf 14698602707) (lf 8892402629997261095088))) (node (node (node (lf 73733) (lf 3416479) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 16643981319) (lf 1368103) (lf 1368103)) (lf 8523341871) (lf 139103053766869)) (node (node (lf 401425) (lf 3260715) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 126455917625396) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56629748359235) (lf 1612349146651181126)) (node (node (lf 13745439023113) (lf 3473751) (lf 13745439023113) (lf 13745439023113)) (lf 16174686381) (lf 6376005711) (lf 69826438291503)) (node (node (lf 2214846491) (lf 3506559) (lf 2214846491) (lf 2214846491)) (lf 136901614280873) (lf 121510330785989) (lf 25233924152))) (node (node (node (lf 1630343) (lf 3162383) (lf 1630343) (lf 1630343)) (node (lf 1035920284480454790) (lf 14227767313) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 17248542905) (lf 6376054863)) (node (node (lf 14161191059) (lf 3473719) (lf 14161191059) (lf 14161191059)) (node (lf 11879686315) (lf 14227767368) (lf 11879686315) (lf 11879686315)) (lf 1035945575865442438) (lf 16712016103)) (node (node (lf 119307817394325) (lf 3228003) (lf 119307817394325) (lf 119307817394325)) (lf 837768498751226002) (lf 16040714439) (lf 140203773485263)) (node (node (lf 14966579355) (lf 12482723845) (lf 14966579355) (lf 14966579355)) (lf 105016045559987) (lf 1540282755446358086) (lf 141304224653533))) (node (node (node (lf 1286289) (lf 3408153) (lf 1286289) (lf 1286289)) (node (lf 101716168335525) (lf 17046683665) (lf 101716168335525) (lf 101716168335525)) (lf 1153025970829394080) (lf 140202699612319)) (node (node (lf 86321931657363) (lf 3195205) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 139652204838996) (lf 3154468903) (lf 3154468903)) (lf 120410282221763) (lf 1071986469458493610)) (node (node (lf 87421711769747) (lf 3375473) (lf 87421711769747) (lf 87421711769747)) (lf 103915996881045) (lf 131955422757008) (lf 13577312605488510795824)) (node (node (lf 2885984291) (lf 16643981317) (lf 2885984291) (lf 2885984291)) (lf 68723570860085) (lf 136903762043093) (lf 141304358887647)))) (node (node (node (node (lf 9518817198302440767492) (lf 1157564759124410608) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10773132750418740527108) (lf 14227767303) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 16980091061) (lf 121510733439131)) (node (node (lf 1433745) (lf 3227941) (lf 1433745) (lf 1433745)) (node (lf 32438613270563) (lf 119858042454056) (lf 32438613270563) (lf 32438613270563)) (lf 46734143692867) (lf 15637979301)) (node (node (lf 5838659603) (lf 3162451) (lf 5838659603) (lf 5838659603)) (node (lf 62125695672361) (lf 16644915320) (lf 62125695672361) (lf 62125695672361)) (lf 14832738507) (lf 139104396091597)) (node (node (lf 10805813403) (lf 3375485) (lf 10805813403) (lf 10805813403)) (lf 8120639541) (lf 14698569875) (lf 811091))) (node (node (node (lf 1122437) (lf 3547567) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 17046683655) (lf 56628003282983) (lf 56628003282983)) (lf 12819325087) (lf 139103053717709)) (node (node (lf 1450129) (lf 3211569) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 138550545711156) (lf 1417261) (lf 1417261)) (lf 56630687883331) (lf 13208364209366475784230)) (node (node (lf 31338296188937) (lf 3391835) (lf 31338296188937) (lf 31338296188937)) (lf 434227) (lf 7449731147) (lf 132507192090855)) (node (node (lf 2080595991) (lf 1089543) (lf 2080595991) (lf 2080595991)) (lf 16711622809) (lf 121510599237781) (lf 136904835801273))) (node (node (node (lf 79791760533807327459983364) (lf 3293455) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 14630469649) (lf 26940786663461) (lf 26940786663461)) (lf 12685090993) (lf 8523603999)) (node (node (lf 12013756563) (lf 3391803) (lf 12013756563) (lf 12013756563)) (node (lf 11879686309) (lf 1917000) (lf 11879686309) (lf 11879686309)) (lf 1477224663142154308) (lf 136904835915945)) (node (node (lf 6789122479188201341064) (lf 3424615) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638464533) (lf 5436465229) (lf 9372026984762366017742)) (node (node (lf 8191210140627843104918) (lf 14227767301) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911276715) (lf 1540282755446259734) (lf 140754468831420))) (node (node (node (lf 1417349) (lf 3522841) (lf 1417349) (lf 1417349)) (node (lf 128104984289447) (lf 102264782405656) (lf 128104984289447) (lf 128104984289447)) (lf 4765294659) (lf 1004422578034032798)) (node (node (lf 117108525670547) (lf 3211591) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 131955757547606) (lf 7449468967) (lf 7449468967)) (lf 129206509461699) (lf 68727060930637)) (node (node (lf 120407060603027) (lf 3482023) (lf 120407060603027) (lf 120407060603027)) (lf 846776247694688404) (lf 5704933443) (lf 132507192107241)) (node (node (lf 6644097059) (lf 17046683653) (lf 6644097059) (lf 6644097059)) (lf 68723570810909) (lf 136354006221012) (lf 140754603065566)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 14630469639) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971869) (lf 122610245001371)) (node (node (lf 1695879) (lf 3408169) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 136350717116456) (lf 102815948431523) (lf 102815948431523)) (lf 11953868503918561476612) (lf 15570862244)) (node (node (lf 118208171548823) (lf 3391829) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318524526761) (lf 138554572243056) (lf 97318524526761) (lf 97318524526761)) (lf 15906513101) (lf 9298240007368015970476)) (node (node (lf 10805813397) (lf 3473789) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 186922681647172) (lf 1728691))) (node (node (node (lf 1105927) (lf 3227913) (lf 1105927) (lf 1105927)) (node (lf 6912532515) (lf 11274616849) (lf 6912532515) (lf 6912532515)) (lf 140200551866543) (lf 1135028616763703452)) (node (node (lf 1812111379) (lf 3391797) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 117660227125306) (lf 7315234859) (lf 7315234859)) (lf 98531217821735768159698950) (lf 131407143297191)) (node (node (lf 10330428900450345582600) (lf 3318163) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 483379) (lf 14027448523) (lf 140203907735783)) (node (node (lf 6375596055) (lf 1089553) (lf 6375596055) (lf 6375596055)) (lf 34638710399019) (lf 990910679573217428) (lf 136904768684216))) (node (node (node (lf 237585) (lf 3195157) (lf 237585) (lf 237585)) (node (lf 26940786647049) (lf 1916945) (lf 26940786647049) (lf 26940786647049)) (lf 17248526513) (lf 69825364451359)) (node (node (lf 29138736029715) (lf 3195197) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 17046683720) (lf 15906218149) (lf 15906218149)) (lf 1477224663142137864) (lf 136905372803241)) (node (node (lf 7969822190145161576584) (lf 3178861) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464596172608782356) (lf 5436448841) (lf 9372026984762097385646)) (node (node (lf 2214830105) (lf 14630469637) (lf 2214830105) (lf 2214830105)) (lf 855787295844221098) (lf 122610110881943) (lf 1153060608667254972))) (node (node (node (lf 1679533) (lf 3277083) (lf 1679533) (lf 1679533)) (node (lf 128105521160357) (lf 119856968712216) (lf 128105521160357) (lf 128105521160357)) (lf 5033746499) (lf 6376005665)) (node (node (lf 117110136316053) (lf 3408201) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819243183) (lf 126458467762266) (lf 12819243183) (lf 12819243183)) (lf 1053955576194228418) (lf 16175177963)) (node (node (lf 120409073901723) (lf 3424627) (lf 120409073901723) (lf 120409073901723)) (lf 3825524759) (lf 5839151123) (lf 141303419363537)) (node (node (lf 11476967587) (lf 1105937) (lf 11476967587) (lf 11476967587)) (lf 11658900734477227884572) (lf 136354006204568) (lf 1153061708313116862)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 11611218085) (lf 1916935) (lf 11611218085) (lf 11611218085)) (lf 4228341791) (lf 999920078253801626)) (node (node (lf 927837191354318982) (lf 3522857) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361715875) (lf 12080185396) (lf 129204361715875) (lf 129204361715875)) (lf 14295867589) (lf 61029808365639)) (node (node (lf 963857191877664902) (lf 3539285) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 132503030849705) (lf 139654889193596) (lf 132503030849705) (lf 132503030849705)) (lf 8707854109071898132676) (lf 62129856897071)) (node (node (lf 14832345237) (lf 3383707) (lf 14832345237) (lf 14832345237)) (lf 12416622761) (lf 1531270608053633044) (lf 25233924152))) (node (node (node (lf 581639) (lf 3244301) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 12482723857) (lf 127004935774371) (lf 127004935774371)) (lf 12819341473) (lf 6376087639)) (node (node (lf 82814444134824463330082835) (lf 3522869) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094009381) (lf 131953878499386) (lf 4094009381) (lf 4094009381)) (lf 127008023109831) (lf 127558852591782)) (node (node (lf 119307817394327) (lf 3473761) (lf 119307817394327) (lf 119307817394327)) (lf 12148170915) (lf 13893198023) (lf 140203907735727)) (node (node (lf 12819112095) (lf 11274616837) (lf 12819112095) (lf 12819112095)) (lf 11584834534455804051498) (lf 1761367) (lf 208915598770236))) (node (node (node (lf 368645) (lf 3211543) (lf 368645) (lf 368645)) (node (lf 10920724715757726105608) (lf 16643981329) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 17248428193) (lf 122610245099727)) (node (node (lf 46731190542357) (lf 3309887) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719403) (lf 15705210964) (lf 3288719403) (lf 3288719403)) (lf 1486237360290619458) (lf 130307900137643)) (node (node (lf 50031738740763) (lf 3244399) (lf 50031738740763) (lf 50031738740763)) (lf 101716973740197) (lf 101553901283135817486237712) (lf 62129856946225)) (node (node (lf 10805813401) (lf 1916933) (lf 10805813401) (lf 10805813401)) (lf 855786745484361882) (lf 999917878962176150) (lf 210015244632126))) (node (node (node (lf 647185) (lf 3277089) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 136349643374616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 193520355377184)) (node (node (lf 7822230218758660702340) (lf 3539273) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040452267) (lf 138553095848026) (lf 16040452267) (lf 16040452267)) (lf 5167996997) (lf 16980484331)) (node (node (lf 981886983952621714) (lf 3375481) (lf 981886983952621714) (lf 981886983952621714)) (lf 1396149973103820838) (lf 14430150867) (lf 141303419314385)) (node (node (lf 12013887651) (lf 11274616839) (lf 12013887651) (lf 12013887651)) (lf 16980091067) (lf 12765570287405265141786) (lf 17249067261))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xa45ed4c4798be270c62389bf18c6276c633837f0f260e8c016802b0052009c12f8897104e245c2ce89cf18d7179c634c6c70f6d319e0158027189f23044188c4e98cb0e8c3d94c63805a00ac014802704be225444b8831104e23044a5891706fe1e443c986ab0b3a128c4e785e718c315fc2f04c5f805600a4197835918b30dfc5a588b4988f0eb462c832d065e0cdc4e18c47138d31762188b4498b300b4014837f18b223042f38831139e316e48a85a098b300ac014837f118220c445a83591386315e36a8c209897000c0958c4a98ab190c3f04c538c7a177a625cc4b137e3146015802706a70d4c12f4c039806226a627c89504bd313633185e498973114196832f066e270c624c9c7073e311e1fc822106d131161bf8bf197e223023fbc32908d51ade4da89ad0d6e19a4335809e8d6f26d44d685e5097e1adc04f84350fed000e086800298872f5c1aa4c4189e6188a45fc82f117d30fe1d68329050d30ee61d8916987b308c4e14c3b904e30e64c087a0986f104403c4c3598321e82611c7a3130230564c988b706b1000e4e98003137e089c095815b020a0dec1be8c1513ce1b546114c33905a2472618c8090f6930be25185e0985b0d64615c91d184b250c45e4c2383a2048c4da89ad004a0eb461189db00a60a1c18e8c24985323dc613c993122d30964da89ad0f6e1ecc35f844b097e17540e7809e984700b401387b3100620344e589ef13c6157438d84d70fbe305c47a4c21874e1eda60ac1231829307e1cf82210501307638d87a718371f7c60cc97f182f267c4ce4c15937e089c4da89ad005600a40128c150f46260441388b706b2270c1cf822100a60a1260ac9bf005a009c3d18987105623ec4e584d70aba1b4c4f14c138aba135a608c6a7181f2f144bf4c0d930626144b54c0b8cc21792604c81f02c9301e25586a6980b23ec601c96f130d224e4be889298032ff43d94003821a000a5ffc83111992fc64188be392fe1e8a478c7ff0f99206e19885fb805600a41ac435397de226a002c4d317e62272001c003025606bc082837b06fa08c41168be317e2279c4e589d300be01744d9802d004e001400089ab06a6022c42388491096204c40b881b115a21cc47885fb02c92fe62ae867886a70c240e8802b00522f3447a88f71062209c466899d116e2ffc1df8353138e270c5fc83f9074611aa5ffc30903a200ac01483e117f211ac5fec3a306b2270a5fdc6c70f612fe6401880d13de278c39087de97e306bc095822d0462272c5f88bf7936600b401380051356022c425881b11e21e9c25b898917eb134c5f9c82d11f92fc60958bcd11f62fbe41589870f452fb637f87ce800708c40014be98962171c29a86a68007000c0d782e717d12fae492898513452fa6095810d17c52f9e1d18be5901a1eca5f1c9b3005a00ac01380051356098c44e882d11fa272c5e684d317c3022c25b884b17bf25f44784bd9895a134a328c5730ca212c42e34bd58f46279a001c05d035e0004173800302ca04ac08289b3005a009c00289ab021a08c45ea89e717b2022c425881b11e21e9c25b898710562f7647d84d313952f6e2b6859c97b304ac3d38987105623ec5e689ca97af1e8c5cbcb97116d2f564e9805f136600b401380051356272c5ea808b108e212c409881b115a23c42fdc4b709a623dc47c88271052245c49e83130aba19e401680290c7a17ec2cccbbb0b32273a5eacbcd11f220a449e855117a7190433c4bcd805a009c5e648a7881e11aa001c2e700be000c40fc877103e229c1484bd18ffe2f3e20787ce979b134c29284d6979725844534bc986620f9c1aa4bc7865e0e2c11883590d5622d45e2c99f12952f0e28c80789783068431c850f0a3a1ba25dfc6ef0de201925dec49f0b620dbc206840b00f12e962878ba4977715fc2f385de97731a5c34a851b0e1a01e25dbc6970d2a146c2504bad8a8e2eb25dac74d0a8e027a5d9c2a30dd52ec611f86cf0d7d2ebe39786ea975b0c1404f4bab90021fba5d4c17102f205dc5d48023052e0a7403c84e3013d2ea60b8817709ce13b403c8293013d2e9e28882cd00f12e9628887cc97471e5c1e5861c97430a4c1ed4b9f887210dc04f4b9d8b2e128c246848a97371cf45ccc7fd0fdd2e5e4c98980972b04440878b3e9727231c5c8c96f12a12e3e4098111108e022a5c6c0d50b352e2e1aa8b8984061a625c3c0cb0f312e1621c866b0ff12e0e06a835897030f640e6861c96ff05e430e4b7d885e0f625bdc10d07012de6118837e96ef04340708b758b96166c5b9cb6b12412dc628e86e296df1b743f387ce96db036c2cd4b6b906224525b4c6990d261b541124b678b1e16340114b658c5601e25b1c40916912d861a1834500452d7e37286eb05b2144403c4b5d8e921d1c04f4b5b90922d660328b57902e20f25aac811001d2d4e27986e896a3038c5a7c00f00ca20444c5883a969b25fc5a5c99f11812d26383870500f12d1e27886650c352d1619e83f907b12d0e21087de968313b42454b3f846e08e459ec00f011620544c688489677205c59cc84901152cde3de8b3590522652599c7950f3e25cc4cf897e966312043714b2f8b12162c0114b2d847e1afa595c21b06820d940118b29893a16e2593c7970b06161407b8023164b084c1b64b2381ee16e2590c031018606440bd808d00f1) (ReplayFast.packedGroup 6 0xf9c1e04cab8aba1a02650c94b133e23d25eec5730c7e1802433c5a1139d00164e98105000a04ac5ee83890f6630044e585e7139e00b401480270b42245c41388f709ae15744f186d710cd30061c487b497bb2f742f389cf13962ff60168029101a32fc4f14bdd805a00a4401880d13de278c5ee89cf0b42245c413893b0cfa18f43218cda97bb00b4013857f1776178431e84a313961574269868116d623e2433c391137d00164e98867000a179c4e789cb17ba2fd601680290b412f7648b891d104e20b445e88970f6630041d18bdc912f23dc44b802d0056009c655825f17e92f7619789c2800b219c4e98105005a00ac0148bd513860cbc5ee89ef19420df400289cf19de0d62002c02d0056009c2bf85e10f6a272c25183ad137e001412f4bdd97aa270c197802d005600a45ee89cf06b222f4416891d17b616744eb85690cc2177a5eecbd513860cbc5ee882b11762ff2650cbd513860cbc016802919422ff44e78cef917a20b448e85a097bb15fc2f084a3005a009c5ee4cd788fe130a433c9d3020a00b4014802710ce179c4e789cb100620344f78cd713c5219e677841b13a60414016802b0052009c40489eb19e6273c2d08917123224744138829105a219c44b8995117a04dc3e081d107c233d43db84610daa0c2413189be99eb00ac01483a313860de41ac4cf3901a278c01680270afe2eec2f0863d0946272c2ae84d111f233c6414893d0cf133be4e98105005a00a40138803101a27bc4f18cef0bce273c4e58cd78aba168448b882711ee24ec2688679094618f43218cd70bc933be0168029004e272c2ae8cef139e168448b882711ee24ec2688679094618f42f14cef8aba00b4013857f1776178431e84a309a2326447a4ced865e0d62675cc13139533a631e868099cf10143ea4ce582f20f7a671c70b00f1338620787d0913f097c417c82f113d337e37b878699bb1c943ee4899930a226266dccd70bbd336659a87c099af161c4eb4001821a000266ac70f196d2cd659a88b899a72cd448c4cd1991a273a667c6490fc133363348ccb8e961fba664c4d11395331e33e8cc58fba330e60b893899830c0404f4cbf8b42157448c868316d720a449e4873923a1f04416899890d72dac4ce459985be0a42001c6cb0f6100064e98003035e00a4013859906ea0df41bc800110d621ca65ec86d197720b44c487a0996719343408c818a521f72435c02d005600a4013813710ce21ac413882b116e226c47d8c0104be272c5fac9bf09ae1b5c65c4bd587461ed2000c029004e0004439ccb313cd205e4c988b680bb30d43ee400180ba26cc0148027000226ac40189ef084e10840b18873102e2124045864d190226744188865026d16660018029004e2fd42cc837706f604dc433886b10da209c415882d116e23ec4c48bd5139632ac600c02b00523002655c02d004e32ac26b8cb98aba278a5fec02b00522ff43da4ca1805600a45dd863d0f6a0e8c65089c28b332fd4001815b020a16641c48391072a26fc63e89e68b3300a4013813710ca20c4460837f065e0cdc4e189c70b3231744f74cb78e2201e25fac003035e00a40138bf506ee04dc432886d106220b44ce8989196e27bc4018bd4996f01744d9800113561f843ef864d0c860bbc6524cb5875a1eda5fac003020a00a40138bf513de200c4f3839519671e8409b8cb1931232be4a1886c97eb00b40148599072a279c404880d13d6278c5fa89cf0b42245448b89191062209c414899d127626543ef86830eba1ef25fac02d004e179c2bf8bbb0bc218f425187e113962fd44d34599805a00a4013813710ca219c4368831104e20b4460899d122e26242cc4cad9052260a438c98b10e132ae36586d713b608c44df4ca98fc214d43ef45998fc20dfc3d0863d0f2616644f34ca7867a0f62652c08b02ca2124651c98d10e5000e086800299430d6464fcc99116930663d08c190fc132762e385330fb9326e39087dc993320c44ce87e0992f09644df4c95880a0f62649c3670d3132360168029191932464c38b910d51323e24f8078991b15ac2ce4c859056226a637c65f188f13c43114c3d8e2a01e2001cc4713a630f420d8003025606bc0ad810500ba26cc0158029004e00044d58379190a276c63789ef0842109c4e38163168a21cc4e1881706b2212445a88b7011620c4413864d133a225c6408c871917097c4df4c81901a1f7439089e298df07440158029004e31bc4eb8c811913200c643c6cf075a1eca642c41b02b601744d9802b005200044d58c8513de108421389c702c621cc40b884901161c943268b4513860d6445a8831133a1f72642c1d1005600a4013880318de275c63f8c81937e32044e18359190722dc413889704bd3206401802b004e0e8c3da85e704be273c44f8bdb105e247a63fc3ad18fb1b543d94c7b90e6263442f4c3d987a311a63bc7370fe130f6095800313ce31444df837913ce00ac0148c77187931e631787cc98ef279c20d815b18f227bc2108c7698f3106c0ad8c6d077231de5a289c698df26d44d685870cc2187431185e5039e1fe4242850f0a7e2d7427b4c6d873e07446378465081e31b263acc670f4531ce4c08c7193262642637c7ff18db1e844f58c679302312e41389910f81311e4e98c4b13ce000c0958105188d318e2f387b698bf179c3da4bdb805a)) (q (ReplayFast.packedGroup 6 0x2d526b4c2310d55359e2b78571169d359619f83410045358e460899f10c9358606a836c9abf1c6435c4815931a20525adcb5b0115357608685cc9ab704341c14ca19942133a6acc32f0701355e1d382889aab03741ab4d538c7a187241dc83b00c9354659b89829a9f10c42334d4d8ad6352e070859a96772cec41e4b5590262d526a4c41b07c2119a6a3c4ad0b8d35163ce80e11a872624619859a9a8303841ab4c6f8b0e31ba69fc08b0e52213c49b89629a7b262c4804d3b8b02187263cc80b1a7230dc3878c789a731f443e7863119a934de3e08d35931e34ce418899d168534c6065811a986f104c61b4d2f8a2e144c3494d2d8e76090c35d4d2b974a13d2694c7ef0fe610d45d64d0b897e342a68cc5190941345601084bd0d721afc39d82449a1b340c38987151a19343e68187110e1e34364d980791a13104c3e84d038f9a1f3c20889b297df0e5c0258136979b2bd42f38ae6971f190c57e4b658b0e188c30d85e5019218b40bd4b27837a072423349b38c5a2d9244dc5430a6e1e2a02fc897164e26fc1c9805e90cf103c1b5405f912e2fbc43389d3164e26fc4e5805f136600ac01389ab113623ec12f8263179a33dc1708313171e22b2433c89713961e7400089bb020a00b401480271302261c413882b122e23ec26984a310ce31862f48c6099fb08c41a94b279a06225c68a8d030712272c59389d3112e00044dd8d0f0f3a276c4c08987104e20ac48b88fb191a273c07b8cfc9a07225c68689cb112e2c9c4e9800113760e9468189cf01ee1e8c4c3882b11f62f644ed8cfd99ee278c36689ad004a08841b6869706820cfc24e8022964f00044dd8b270bd2273c67e8896964f225c59389c3071e3424593c897020a00b40148b271a32273a65bc19b0a3a32da593cd29000226ec08289b5135a009407b8b2702a616dc2dc819b0a3201e410e840b06e134a644b800113760e241d28d0c9a4f0ca42314d25805600a46764d099a12270a691c21d06460a2267eccfd0f39346668c85e10ad234862ce8917104e347e4c0879c9a33272c2518d189a3b268c68dccad0f39346601680271a21345e4b788fa9a2b0e3c4e14d1398361e72687cd0f17b134462698d0f91f620ac4c3879c9a1b23344e14d0b8e721ae2684c8cd112d341e37686929a0b089c3614d0398763232680c63f0cf933fe2108cce97b300b40138bd899fb2604413891717e933ee613898099730b5403c4c6d8946089c3604c4987521ed25fec3a90f65225e4f3889717fa00044dd8c49180200b401385ed0bd6273c4e589d319723232624c3890f652ff644b89e717fa31241c586d5137d31261c480011376200c40689ef13c631244e9864918da1eda624c389189133ce3f08cdb8f7a334660b898e989300044dd8c158bd61eda5fec9e7112e0e244e18c150f520e2400089bb020a26d44d6802517f9305600089bb0f6e17ac4e98803101a27bc4f1864918d9225e4f38897000226ec60a89d3075e00b401387b30f6a31244e58cb9922e209c47b8cb909ad31262f68cd0982b00044dd85eb19b61ed244bc9e7182a336c62489c3000226ec401880d13de278c3248c6d0f6e225c4e54cf1932a1ef260ac9e71892270c00089bb020a274c2f58cf1139e00ac0148bf5123a20b445e8cec912f00ac014832f182a225a678c02d005600a4013857f0bc2128c4e584d311ee209c45b8cec99731b4465c4cdb80020ebc4dd4cbd8c92333c64bcbeb0b8d31464c28924989331445ea800113760ea43d985ed1891322e5b985c69903267c4904c5198a200044dd83a9020a26d44d68025100620344f789e30c9231b43db8bfd8daa272c02a815702aa074407b8bfd139d31b62f689cf139632342ae8cf1123131464e9800113760ea42f587b50f6e04146798c49939e2fd448b8827112e272a000c10d00012376426896111b9308e11086d30d29235e4c688d697ef12b435340058b021e62000c001000a279c1cd88cd805600a4428c32f18451fde37b86948d6f149c6404001820a00144f389c30212322c000885113de009c0148395197a04dc0e881230f4225fc4c089871062209c41588cd122e23ec5fa89cf0d6e336c3fb89bf08360e7c23283e118d91ade4e9857f11f607444da89ad004a276c67589e313962fdc02989bf073e0ca43668469050e10cc35b4bf791f62f34628822d17ed1fde0e8839519b6312467589bf13c61fdc1f083f90782271a428c9c3191621423fbc39f0fed21460138029000a279c1ca89d3020a32f409b81d10f4225fc4c388311056267444d88fb192e21443f04c978056009c20d837d0842271c1fc846708ca0c241cf8c96926b262c49a4c8b800a279c4e189d3020a322c4f587ff081e27bc1ca87a1135a00a4013802512fe261c4c48831105620b44ce88fb10da04dc42887e1083610844e389df067a0f5c1518cf9965e1e62645c00513ce0e543d08987105623ec64589ef100a33ac4f14cf7805a009c6094ceb805a009c6754cf5867a0fe41b44c49872a336c4df832d066e312266dc23118a1322e4e187d9004e00a400289e7072a1e844c4882d10da04dc0e88987105623ec44d897f106226743dd81050056203c42887e108360df421089c707f2322c664c39f06521182428c02d004e18f433b864313ae161c2f284a319912096045882510a100160868004997f) (q (ReplayFast.packedGroup 6 0x38d61f085f30f822992719c0af015a11843f5846a9bcb38a452e863d1bc938c61f387c09c5f0e3c51e4e299b2a20146ca85f314ca02c40578e2914c237443c48e2d8f3a1bb46a84e299ba238a2715cc81127138a605880af0da21e2a6bbcd771481389e11883829c4b37443f84e23904e38864c887bc9bfb1bac52c4dd18e6229622f9c82d0be6024404686270cdd36564168be38122023433a482d8be637f46e8882d18be2982416cdfd105a36545328a690be618f47088be29ba337f44168d9514ca29a42f9863d071237445f18a609c3f1c6c3ee4be3815e02b45f18831133a1f8420d84671c3b0f8463a4dd18afe179c3d88e1d0bc2128c36886c70daa297452a8a390e3608c43ee8dd10d5938762f387b10712041436886c70daa297452a8a390e3608c43ee89a3105223144a783831c371e443544e13811a27e409d80c1023537f64168d950be615fc31e8091011a19cc305860d1c2629842f38dfc9c331d8c70bc99d133e259a6feca6914ca203452e8dfd0f560eb41d1844708a628f470b899d1062263c3e087bd07ce1bb452083d91b821a5270bc08f13f21f743f087190e36108452c8a5514821aec5d982449bfb29a453287b71c2e1ef44c78831133a1f846fe841b08422d145204e178122023c3768a590d8e38563ab86e29c2720b4048808d0ce618343058d9514ca29a42f9863d1c22384c22384530f42023c034897f130220c4413899d13221f743f087bd0e3210843768a4107b20f6c1a186e3054d384e2f98e11105a36545328a690c7a1e8405780ad12fe26044188827133a26443f087c108360f842304e11815a02ac1c4838f072a28f451a8e0f8bd2383607b81589c1733443e04e098e32381e3de8e0599a21f72701cd510f3d380638d8dff9a3a1f726fec0af015a01a403387dd0fc21c6420d8a5908c21bac20c83c90f3137ee33e8df98f82379e638893a9b2b17cc048808d0c4e19ca416cd9514ba019c03586610c7217cc31e882d1bcd30be3ae8678905b1fec2f387b1105a225636a8a38905b1fec2f387b5071229742bf8067137237ec52a8bd5148a28f42ae83af146a08c4197804b105a097c1018895106223d46fc4895812227e44608383020a29642f086ff19ae1a62416c895113a20c441688c111fa0e0c26a8105185d37ee3fd85e717f537e626b84d5091a128c2dc85e1018203ea415c96d105624fc33c4df58e321fc26f9c0f106dd3656033806b0cc218e46b7c7fd1b2917ce03580670be635bc33086349adf245c31e806b00ce29a431a860b1ade297452c8df30df202c40578df50f121c643ee899d106225fc3ce86d114c137de2f58c489beb37cc37c87710dc537ce37c80b1015e202c3c64df1906225fc3ce4def816202bc40386cb0f1535be6b789169bdb1c643ee4d6f94d218f46b74deb8d8e1d5a6f4cb610f3135be6b78de794c237965228de397f237865b5879c9adf02bc0568a4517f224e4418899d0fc2106c21088091add377e3ee899d106224e46eecbf91489376e07083589bb308c43544dd786fe37564d18dd3930a23126e8c9a31b9f26144a74dcd88421f926ddc38f0f4136a66a187a2973b1be452c4b75815e02b41c488a6922f01ac033863a8be70244046867500d6019c2f9863a9027062433e45f3811a0244337860b149229345ba8da90c7a27e44dc8dbb1b9a29842f98813173a0d040118121122e1e8405780ad01560e240a783630ffe11aa5ceca3d14c218f44fc89b9071e1e8448b8b611b9d245e2b5897f130220c44138921122e2e742e34dcf811e01a41528a590dfe1ba2409cb750be6048c5248a61149a18f40f1833f147a0e3c3d08a3d0ad627d44da80a112fe26044c18831104e20a44908917127a172c2e385971b0e02d4088846f01c6003c408881310f2076433e4dcd9492370c3fd87b3149a15ac52686c70da229545228a5d1b9712b46e4c55d0b8e371e4908dc5906224e433c4dc3875e17c26e0c069137207e41124dbf925236f64a188c89b7736a43cc4db59246264c4ba4d959b2a29626cbcd971b5b0e543d04d978ad6365a5baca49149a36b45308b750ad618f46da8a35072a36e66cb87a09b6f1f2c2334db5815a02ac0ab8151071203546d14b6b96d6260a6d6c091011a01ac0338dad0cea1fec31d4dad9b5a1ed26d9c41b0fc136c61f087c09917322c6c34dad96ea36a4526863d1b5a0e8c51e4daf924220c449c867c9b5b292405680ab00ce26e41a48b77146a05440808d6d818a1e625bbc56b16ed2dd6524863d011a27e45ba8a611b5a047a5baca4d020a2dd406a8d6c9b5b02b4055808d13f204840608dab875e05626b6c105149a15ac05680ab011a27e42e58921106225fc08f8d6d02b12dd62b58b749b5301ac03386090c69369e640897e9b2f365c4bf4da58ad636726d1cc3b1b0d36863748a589b3f023403380d102f9367608685ca997732ec4944d9b80ce26e406381009b3324546cbc10d106224842e54d8f9b1e0d5a6cac0b1015e1cc437c87889b271c643c34d918ad6165a6c7cc81116936362c7817a9b171c643f74d89874e1eca6c3c56b0b35361603580670b5e18d26c1c4f70c4536063fe87ce9aff1ff43e64d7d89ee18826bdc6490fb935e60868a349aef0cdc1c04d758aba1d8a6b9c55d0ed935c620d84211adf119c1ff8a409adb0e243d04d6b8aea) (ReplayFast.packedGroup 6 0xe3c51e840f08c22e0c21d4de9820a1e942c38de91d460e026f4c1050f4a161c05780ad0836108452083ff08c23a9c6f48ea99d460e0a753c08d13f23a9608d8d3101920f626f4c9b913f20eac51c823114aa12f46f44d77849e1e942c3879d12fe267c46085df020a35da751c32d0f3135de3ff87f3120235da750c5c70d4e3a7e5c889269d3b0d1c3cc4b9d816202bc5ce4d71815e02b46b84e9b847e1aea3d2c06700d61e9431c4e5d8d8e1aea3d2c7a51489393665d85c69c9707e434c47a58f4a1ffc6ef87a50f9229445348a610c8639723d2cddf14c21e94528824f1c96393452e4e998c86378a725c0b1015e392a726ca45015a02bc3f78a690c862fe449e8941130a250c4c189a70f4e1f841c48e4c9bbf1e946ef8a589d2b26943b58e8f92de25b2746c48d148a3996256855d099d377e04780691372024403586ff0dca1b8c27a8021090212241528b6917070cf43cc47a58f4a093c047806900ce26e44fc809100d63a345c18a611bbe399474a87570d8e1a4c34a8e8f0c6a12742d384f50f321ba474bcb6105493a563fd87cf0f6a10f43f94e65811e02443aa87530ff62fea6efc08f01221f1c37f8bfb0ea52e0e7468a5d0e322944033806b17061bb431a8a450aba1d8c4b5896d130a25bc4c1893f0f4e2fe4708863f14992e0e7468a5d0e3229445c18ddf14d133ee3ce8cfb0b2d377e3218dde97072e0c52a87a514a2093c05680ab00ce01ac31a87ff0f9e1fcc1f0840f087a0ffc4808a3d14820cc43d08981132622dc1aa83570406035434c869502b2169c3588a350bba39945264b8380ce01ac31a80911d1a1a7452e87a514a2093c4fc8a451706335c2d385dd149a3a4e2b9863f1b952e0e5228a5d0f361a4c34c86d90406088451e879d1bc6260431f8993149a22dc2bf8e110f3216e41968b829d230d043cc4e8f812201ac01081f709ea1ba2746c71914a229643988a691d163a1c5304e8b8e1202c405788071d131b443c64e878c8637fa742c57f0bb93a0e1108c258d921a5a48ec91d184a0d5a740c6ff14b139fe38d84ad192e1f7273ecdbf070139e61c68e78914f02bc05683a3114d39ee00e80210b2139e608680e1065e361c1c08e779696245273ac6c90d2539ce1be86ac9cdf0e045ca837e9097212c0454e679aa21e726c2c4ad0b993046608879c98e731cc3ce4d6f89fe13725bac6c50d2524061c78b75147920a64c5890109b91e96528824f015a02ac033806b0c6a18e46c28d6f1052053c2f485ed071229345228a610c7e1e9453487a31306261449e8bf91cce29723d2c5ed14c217a4526863f148a1e9452e8e519ca22fe23d2c63f10161e926f7c98513061e9a3d2c0b1015e1e944c1898513461f745cec719173936de38c805c905335bc1278a351b6e29842f38a45149a15cc31f88291cde37bc40380b1015e295425685c71252250c4d38e73173b2e743c44e739bda29a2738c7af08d137be6f7872f14b139be31f857314ba39b62ae8679112b24f44c289251b3920a62f38a4d148a1fec3f787f31ba229742ae88290f66394c52a84ad0b8e249c4b788fb09aa012c44a48298836179c52684311482367419b89291b7a20a2735c10d149939a63848d809b6f36dc5348a350b46093c7348a5d1b5a261c4c1897f1cca25bc4c2899f149a23ec49e88c1148a1794708855d09461ffc34184d50fe604a46bbc41b086235da734cdb714d2093c733c7fd1ba21fba732c97f1cc7267c4908e618ae618fc6ce4db7948a190c68d8db69cb71b4c51c4db7816202bc056893d13462fe43ee87e114ba1c6420d880b1b6d35be0828d6f14d2396c32189f50142048c2f48a4d0ae6172c49189211252264c4cf8943125e24e44d386010cfa19e466787dd0306069c35b82f11cbf022c426896110fe076272dc5a31cb5397605780ad101629745fc893d128226144a18983134e1e9c3f083890836118272dc08d13f2396669887989b6f36dc3c44e57998619f272ac39b0f41392e38487889c8f108419b87e11baa0e026b7c24f1c9629046b785e714c238447234e538e822962723c1050ffe1fcc19b841b1c8d39465b587a69adf293431f8573020a172c5228921133e24e45fc8d6f14b9393e05780ad1c9b106c2344e4b849e10c46cfcd9f0fe539261978e4797e20e02722c9891c871a0c720c943128138fe04689f901ee03c408d4e3d8862367a71dc01f02f2360a6cfc8031b3d38e67148b609c431cc43fc4ddd972a17326cfcddd1c420f6471a8d9f0f3138d630787989c6731cc3e24e2194c21ffc7104e298f2e13cc5a983d50c45388619e8a3d071e27e44dc8b610f2e093c035806714ca18e452c84f30c461e7c1ea898116a6209e41386ed1c41377612789f900d6019c4dc87c91bba1e5c5b083cb0c72188c6f2c4f314b137763e4806b00ce18ec00286389b2b02b405583a90bda38326bcc5731b3933662b48798906333641aa482d8b8e17ce4908831131e1f02127cd951bca29847148a5d0be6299431e824f086229044168e310f8228f41f083a31c6520b64c8882712763772414c389075e35e41c0424f905a29346ca8de514c2200c7148a5d015e02b4234846707120e8c1d683af07c228f451c8a350fe20cbc08687191c6a263c4c889951062209c41488c112d222e41c183550462080c1278a550eca1b1c71bc6ed0d29)))) (q (q (ReplayFast.packedGroup 6 0x89c6cf4edb9282295448b8a4516ca12b42ae85ed146a16b45328edb1326264477087a91dc53b964018a689dc7341c3de4ee1815e02b476fc7bd0f821bb41f086931dbb1ebc2354edb91ee248c49d84d50b9a04a43414ed987c21f0a76bc7190e361fbc5344e978dee29626e1c7b11acb370c3d94b67937227e46b2494194b21b1c3d28b65011e01a44dc89f91282299431386ff14921a4c34a856b091a165c48a899f133a2d9c38c87411af629a25b3c6bb16ce3a5a4a0ca590d8e337c52e87a516ca093c047806900ce26e44fc806b0f7618ec2c08a4512823b545344cdf816202bc3978cde9dab1d0476149418c922fe449d89411326250c4c889a70f7a1f7437687191d2d24664c289189da70f543cc4b37966e2462767c7631d97388c4b44ec994ba29a472cc64917f12d9e0fa8b669b3f0a1c51c4b658f4a29345b28a611cb217ac2c3879913f2093c6cf85e5011a34c271fc40f06dd367e71f87a5149a161c127808f137227e404887991d92188c75f83d107aa2d846cf84bd14b21bac5a986f90ead3b2612787a5149a161c71f87990c4e02bc056808f011a01a44dc89f9012201ac24284f709862d842508ec91d2e1f2c3e38ead0876119a764c9f901221214261806b09ee1ac436d869290d326144344e59849e1e945268b6514c238fc2c38e590bbd37466e889a49d8f0e046decdbd11f9396604689f910121ed41d78e589c7f38fc5b28a61149a019c03585e70c7538fe5328a4d16ca29843d28587049e01a403385df020a245c71f8a3d1d8e3b2452084191c6226544c288c51d9629a4767841b1da3200c3f94ecf865e0e041c48ecd90061ed2765ca411c6226544c288c5065e02bc056808f011a1f64210843b07020e242304ec98f4a093c52685870bbe177405780ad137227e45b0848508fe188c2dc83cb07a2384c2304ec78f4a3ad45264ec5901a000a75ac5870f3138fe3d2891716ca29841278a4d0b0e177c04689f91b2a38fc6988eb50b713b0e40187ee9d7720345ea4eb587461edc758c68f06d93a9e3c9859a9c7326545cec98511f12d965268b65173935de05880af015a26044c18993130a26444d187bd0f821bb41f087890e323a9c3ef4b9d9d6235dc5348a650f4a161c12789b913f22e742108a410f3e26044c989910f7a1bb43cc8e3914b137960c5867c973b35dc5348a650f4a161c047806900ce26e44fc806b0c7638443cf89811306264c4c2899113461ef43ef86ed0e323aea5b2ca4d16ca29746bb8a690f4a161c1278eb50bba17946f2880b14d22e7468948cb91c6232a75ac7a51aee2d9452e85871d6a1e94534824f011e024476187190eb21be44fc80910f3a260c4c289a316861e642618e2914813b0e3d28709011e01a44dc89f91d77296474bc7990dc61b9427981ff1d2d3ad63d28587049e023c03489b913f2024403584bd0f322d8475f862309ee1be439786e503fe0a926e8cb910d4d35de5b28a5d1ba235da757c01f0192360a6bbc24f16ca29746a4c8050fdd2d9652c87a516ca35dc3138a650bd216b43ad879b0b0e02bc0568d4914aa1e64757880f0f3a26044c989910f7a1f0437683e10d321a4c235835f1d693abe6a48a550f4a35dc5b2862714ca17a42c3824f011a27e47568e3d14823acc3ce898113263abc4c88e31147935263d28b651aee29142ae862714ca16b42c3879d1302261c4c1897f132625bc4c2899f132225b44d188c11a923aec20d84311482384419b8e3106fe28f43de82310dda28e411086989d77093c05780ad0ff2367c38c8a410ec638c43768a3d0f820f8434c846106be1e626a4ca650eb61e6c05780ad14d2203c38d87c11a921f7a753c41b08cd393e3ff87f29bcb106c05780ad084229041ff846102863a9a5b2c7a50b0e3aec3cc824f0f4a161c2f28105122e35dc05780ad011a27e41968d3102861e744bf899f11822d9419e8a3d071e0e0420d83ff08c1367e1278d9e96cb161c2f28105019627e40468d310286393c6f28b649d83088413f4e4f865a26e44fc8b610046290419f8a3d071e0e042108e4f0ffe29a275dc7a5122e161c12789b913f202440358ebb097a12843cc8b611d5e3afc31184f70dfe1a4c34c86c91b813afe04680671d7b033c0bd4ebb8f4a245c2c3824f011a019c3cc8ebb003e1214311817b14b21bfc7144ebb93f202442614eb981c2168275bcc05099d3ad636483b29d67007c25e811b0bc93ab63a087ee9d471c643724d779aee29943d2824f1d463ab452a879d0b0e177425e898112fe264c4cf899111823acc1c78eaf14793ace52c8105137227e43e083e11d5e28f4718832f14820e045b0841b07ae3a9c151811500453abe4dc89f91aca1e62756cea3020a35dc53287a50b0e093c2ee8ead14d23ac43cf897f1d5e267c38c88c10ff21fbc20d8381066e38f45204eb180ce01ac708863a9d5f128c34e8587011a27e44c08987132625bc4c889510d5a296411382310f7a28e43768e590b0e02bc05589f9012204541d5827f0442085426187991c520d1a756c4a3015e02b438d879d1302261c4c1899312de26144c8895113461f0435687df16860f84118841b148228e47538eab87561182751c7a50b0e093c2ef4d778f4a161c1278d770bbd37a620d87de9aef35dc534824f0f4a161c3ce897f133e230405780ad011e02342ee8de90712) (ReplayFast.packedGroup 6 0x38641f0835506ae08344488937108601940c486829c3328444e88f5b08c207740de8dc58bee177a597c63d1bc5253e4a78985134635ea068c3ad01a231f24cec55d1c3235ea416c96d12de24fa28bc1c108d1034628b8ad9158e200c4068ae715c2157432480d11af637144ce40d190062b9c28b8ad90c922b1c4068ae1075a093450889d10e321c8c38d872115ba2b7c36786b90d76128c1138241047e2cbc5508ea514e620b40684ea5865e04341c683831b7e173a416c80315ce19244048ae5149227441f083fd16be0f243cc85691059211e638892281a32034570855d1422291c4e78a0f149227440688123094612ec242809f0dc606940ee86ed01161184423830913161db4419896b009a33e64c288f909a903465b0802307b203443cc4b2f87f20cf41b58799090e3d4228bc51718fd231625185dc8a2f145c1d68803101a20245738ae115ca33e45508f890bd61ea4539838d1e0e2b745088a4913a2014c550832f158e157446283e107fa0fec22b8079050e0a2411f8203165e0d5445d879912de2d844b6849b1a0e1d8a462ca11149227440298ac70aba3a94184876b12d6259c4c2899f118a26743ee863d0c862b6c2c3879916c212f435f85e5044e04141c14ea5850e3d4c23082410f2e2d8475284bd0d7217940e08f549e0f2a84563855d142229244e8869d1f1217ac3d48a7300a63e1c3b5876306121bb456f828705123c1c0fa8799043e2da41258b6106062cc27c3c32f148e273c507896b12d2259c4c28993133e22e4462894f132226743ef87dd084e10a4326864301162b6c4248587131a3e1c41e8227050a080c1ac80dd177e1ef27c4c6d50f6d33e61d68f4a8a2f0eb452489d10e3233e47c48ae10dae0ca43c284630f160ff41fd851700f13e2638c87f115ce1c6c6438adc99f31c6450889d1100620345738ae10e362b7436786b90d7612f411f8b6119f1205640a800e9f0f0e0c356810509461f747c2c63d0bc93d3e7a78311131a22ba7c1c97f133e23044c3896f12a20e0c3568f81820a128c2f14f4f8de23d3a617c719100a1ffc3fc8ae115ca18f461787bc96af0c440328b57115d23a64be88e89eaf070c3114ba99d0e2b6c2c38a11149227443768adf1f020a6c7ab89b30c362ea430e4f8187ae2d4c5b04f7f85c60b841bf4f7d8e3635ea473c98d11cd3dee5728f7987fe1f3a7bac7190fb63dd27bbc0c3032204027bac5cf09461af27b9c1d108c13dc60fe81fb07ad3d465b08f5100453dbe25186b89edb04345394f6b97d63672668ccd10f7d3da616483d69ecf1d043fc4f658e321fe26ffcae30c9237fa7b1c2370d0e1aa27b0c71d0e3e237604588dd08553d7e28887169ebb0a6c1ed4f5b8f2e2cbc7acc2a307ad3d5e31e8dfe9eab152404f4f5387b23d0c2304f5181860f627a7c83d111a2efc10680dd06b13d3610183549e97088467a4ea5837a11647524f498eb61eec4074f478cc21fe27a2c38f15413d0e0dd818f03c13d060e88680981f303c3ce4f399e721a9a79fc4ef09153cf64b7871912a21ab279dc57315b53ce63c785cc9e6f260c4c289a30fb93cd627284ef00f2008c1fe816d07b13cce3b287bf18e225a2798c3df07ae064c5af4f2f85ea0bec23083fd16bd3cb61fc84609e571bb43b64f298dfe1b92793c6ed0dc9338e3868ce29e4b0c440458ee5115923b64c588ec9e470cdc21083c09e43160431387d11a763c7e30d82d903262e9403c4f1d839207345dd4f1b895a3c663ce8da70b9d3c5e4ca893d1bca1f0278ac4290cb61f82789ce1916853c4626085390a8e1e1a787c2ff054d3c36318862f00f13c2e1b68369033a03f25dbcbb71e1300d434b4f07806608545974f058a2e158a4bac9750f293c0e26486789e03085434a4eff8b2e30a42694cc1808a330277ec73f086e1fc277dc0450602091277cc73f1def10cc3f84ef5806200d42dc4ef38da21a6a778c57f0bce16da5cfc09f173e19ac3f94eef9452027a776c1c90bc93bae3988ade9dd3007c74ec0211d393b9e30e861f091213da772c98b108d3b8624084f69daf00c40ce8cd49b6b1e546da85c69d9300c401a85ba9d1b399c5304e7988621fe26f8c7371a9137766f8892097270cc41aa49018ffe24024a0ce9f0b8d23f66ee8a5d16ca1e9447e86271492250452a824f1d1a1fec3f98ed70836229c2188a3d14820cc473c8a35075e29143d984ad0daa28e4118838b0d5a2e4c1bf4e8d928229546ee8a5d14d21c6c5b286490fba26744cf89391d922912745c7fb0fdd377674588fc9b3f20043d848fd91fa297436880b1015e3a5c595c80d0f19252e37687bc91fb250452a824f11fa245e38d8ee51dad23f65b28941122e367c3d2858114aa26e44fc8a450aba23f44a5899f12ce23d43b18e8d0dda2cac34948fd928229545b28a45095a299448b87a51b3e16044dc89f91bba264c4c887bd11fa3b8c3768b2b8daa1e6434c8b2b1b813776491893b13ea02844da86ad0d4e1e3c3428a451bba2fe276fc4ad148923f64fa80a1136a3a3452288fd11f223ec2568943130a25bc4a9893d124e1a9c3568bf90f1e1a146eec6471bb93b6e11886ac9b3f299448b8b651282295412780af015a16b42f68a35148a15742568edb0f1e367c76b86a7129a264c4c88ede9b3f02bc05587ad0f523b8c4ca898511f2253c26a86ab0096)) (q (ReplayFast.packedGroup 6 0x27443ce89811306264c4c28991116e24f44d187d315c20ca4231846907c20fe41ff83fd07f607445508ae500f20cbc1c78f5306aa1efc27d82c11bfe3d243ef8cb31e5d2486772808a8fa703445718ac70f3a25fc4cf88c1130626144d1893d130e25bc4b6898113262644436826f148e273c507855d12422a84197838f0fa61d8c3b583091efe118c23483ff03a22b94340864d16751f4e0688ae3158e1e744c3896f12da15744908aa1130626144d1893d1302264c4c8886d04de291c4e78a0f1492274438c87230e422b7c4a8830906461db437686e316762b941ff87d308ca066c28789b30c692cee6ff8f49167525467c78468924309bc5088a4913a20fe4231846506120c74191876b0eda2d1438c86ed0376063c56f809f00f223ee27286e291bb0b34153486d81a22b8c5638ae711f60eac539839f154239544c4894310da25fc4cf89211182260c4c2893d130e25bc4a8896d1302264c45b838904de0cbc6fa8a111492274402983b5049a291c507883d15c20ca45ae8ad9021a0e041c182ed044e23745cf83e106aa080c14186cd15ba2ea62568f38973f119c0e887f3026a18f426685ce96bb1fcc77e8669173d20f61978a73148e273c2ae87630ed61bb415e8f7f062222bc4c6883d1ef638645df48fb81a22b8c5d48aa1071e1e7c4c18985127a09bc56388fb07fe2b9467486ed16ba2b84194846903a23bac3fa87890c7a15343404b5d958e0344571826f11f60ffc5728ce90dda2ea4550832f071e1e7c4c08993116e0f841aa820307f629244e883fd00f225fc4cf8921130e25bc4a88b5d15b22b7c78386e30a1a1a62674cac701a22b8c5d48aa1071e1e7c4c18985127a261c4b7896d1302264c4c8826f19d22b841948ed908c533a62ae8d730ec60c2438c84690fea07446744ba981a22b8c1378ac707f223ee231846506120ca40e88ae10aba1e744c3898312de26144b6893d0ed61a0438c863d0fe909be0688ae3158e09bc5708329100a202c5738ae517520e241d5839f14e62a84424ce670f3a26044c989911e920cbc4c18985134637fc4bf899f118224f44c3896f11f622dc1268a47139e283c7aa87df0fba109c326808b1092263441e888d0f820fb403285050a0e1a0c26b8129025a0e0c1ac81e504193d563ce8983130a268c6ff897f133e230449e898712de23ec4c0899313223d5432685290cf13d561978f350e321bb47a48ae1148e273c507808b1092213c4c68937107a258c3e086d307da1e1c032854d0a0e19e426787290fb61a941bf4ba981a22b8c1378ae1100a2b9c4058ae50f3a260c4c289a31bfe24f44c0899313220ca452389cf141e3d543ef87dd084e19340458849131a20f45d48aa11e921ef43e083ed00ca0f8428284611f1f07443414f8385820d525d4ca1114920fe419e8cc917522d141eb82ff0376027c3998ade9eab0344571826f15c2202c572879d1302264c4c883291ea607446d884609ea71e744c0899313221c644c18985127a1ef437686d30f0e15343414f4f89aa135c23784969e930fbc3e04f3585e20bbc1bf4dff885230be32787e097530ca45088a4913a20fe419e8cc90f7a1bb456f86e51ea60a6c15182a103ba027c79a86e284df0344571826f07120eac1cf8a7315420cbc72a897f133e23044908c2f17522b640868383044e37fa59dcb3b177d37fe0868dff0c921c6438d85cf15ba128c3614ba9985e0344563826f075629cc1cf8aa108a62ea270cc0dd07de0d5a5d4c7d915c639544bf899f1182260c4c2893d130e25bc47d896d0eb6203c2ae8e1917513cbe2138b5a9c33157419783890e321c6c56e86831c321aec35c822709460e0c09484d49c331b2456e4c2f81a22b8c563826f075629cc1cf8aa11caa25fc4cf89211182260c4c2893d065e0e241da8a47141e2b9c2ae8c2f15b204341c0838305da237670c864b0c8e237270cc6810b9e075425488dc985f2b1c2ae826f075603442fb87ff15ca2b8c539839f154239544c18985127a261c4b7895112da26044c988b713220cbc1c4824d148e273c6178b2f0ed61d8c3fc82bd15be1d0456e8f831ec608e47a7426f9c322b9c0688ae3158e3e3c70c8ae704de03445718ac71e922b941ff855d0f3a261c4c1896f130a25b449e8f2f17532ea43b14f2f942229244e887190e362b7456f86b90d061aec25f84bd03a23dc4797809f16c23d527c8c1f707ad09be0688ae3158e38645738f4915ca0ffc2ae879d130e260c4b7898512da24f413787630ed60c2423081d10d0219245d48ad884df03445718ac707fe09bc7c7cad91eb719246f1426f8e362b7456f871901a22b8c563879d1306261449e898712de25b42ae8a111492274434181d108c20c2418e826f0eda1b0c37684bf097a1b9404f8b611eb53d567aa83d89e9338640688f489087019449b88429f1b194c2b985c69f17346c4b54f878f2e0f627adc3d905463d560b980229c3303445718ac70ffe2b943ce898712fe25bc4cf895112422d7456c8f071c313d4637686989e0f291c4e78a0f0e322b7c3a08add095a1ab43538f390f1e1a142e38647172938660688ae3158e2cbc3fc4b5d81a22b8c563879d1306261449e898712de25444b68981132622dc2ae824d1422291c4e78a49165e1fe438c87630ed61bc4377830915be1d045ae8f4b15ba2a847b1832f071e) (q (ReplayFast.packedGroup 6 0x25be4f0896e92c327344b04959938a25624a4c9bd1291251e4ee8946928b27044a249439392250a49bc9d9126d027e4dc809e926726e4499492f936e24ba020c02f008100de4d7803691c300944704055805e0152029c02f00a5013e051804e809b028c026405181460142027c039009d013601c804c80a300e4028409f9362027a00dc01b013d006600c809e802f005c04f4023944a008a4bdca15004525e6508802292ef28b401149759452008a4b9ca31004525be510802292c328340114959940a008a4a4c9fd0045251e50e8022928b280401149439412008a49bca19004524ce4fc8022925f27dc0114095812a008a049c0930045011e0238022808b011401140418082008a01bc037004523864d68022812f025c01140438086008a032c8e100c9003e470800e91072384441408b926e022a410c9371041220649b8880907324dc41c484192c22102411c961104520764b0881c920f258448348b192c222c2442c97d1109213e4be884e903325f440c488f92fa223a430c97d10c121664be8858906f25f441b4689931a1a222bec98d0af924b64c689589207263448148a3931a228a446c98d1119215e4c6885690a7262c42948a19316228242ec98b10b922ae4c288aa9253264c4ba484d93262132489c993125d233e4c988ce9113267c4444845933e211205fc99f017d238e4cf892c91a7238c469486f91c621ba488c9431265243e4a189288a1325bc28442c592de0b120f9c96f03e51e564bd8794921725e43ca48ab92ee1e52444c9730f291a264a28688910f25243444885928e1a222bec9110af9214e487857c909f244c2be450992161422162c8ab058907ce44481f2909b221c0f94845910a07ca05fc853017d022e427808a908321340454065908a019241fc83f00c9208e4208064801f208c00748219042003a40ec81d001d206640c800e977b00d45de4f618e363d8268ac01b1a292e5601d8b94967f00f459f48b7815a22da788c0471e213abe2c78eae9d67006c7594e3b8b1e38ea694c0471a51343e4058d0e902300ac4084c95867a3252466c38f11992ed60238bb4822700ec0894313814e0c4a18ac0a70629076605281d881cb00a40724311814e0c42107c02b041d0836015820c847700f411d44b3807e12ca25bc03f096d12d601f84b4892b00b424a4497805a125a027c027009d0136013804c8abf02a42af4051804e01427cec8091ef13e6e1d18cf49e970e7c7a548a79012229a782c0b11e09337e3628cde99af011c66b4d19806a3462698c0431a61159605885648983011c26044c5808e1312263c047098d130e02384c280ab010402a45678162159a2b1c0b10ac503ee01880fa81ff00c407f40fd806203f2080c03102010cae057832a80a7010402941e1815a07825d6c0471759046e021811a823f010c08f411d80860472124c0450491091602282448243010c09044a1806a1282081c0310205091e0228246849701141254225806608927a1c0ad1e853dde0188f769dc3143477048118d0a1a1c007820d1022262c4454f9997f22b1a60cc64318313e4e4058f929f2f13c430d4983930626144d18cce96c313c437448f9897e1b0a068c8f915c603442188ae708362d846894f958df21f3a7c9c3ff116e11aa7c7c4f10dc52d86068843115ce2844524842d085e027c38c8adf1a3a106c66787e116c22b624b6c5490a761e2a492c7850a7a1e3247ccc7f01a210c4573896d11f21b345248a11085e2494571842d013e106c6858ad91a3a333a775c227188925b64928ae315c2034447c843115ce2844524842d085e027c563855d0f3a260c4c289a31dd61e744c3896f12da3a1c3b18adb0dda2b7c7bdc4f10e861b8a775c0d108622b9c5088a49085a10bc04f841b1f1d2d863218f7a924b23e4068844708622b9c5088a49085a10bc04f841b148e273c50789d1101a20245708ae51e962a847c98985124a3bac25184bf09762b645b086490f3215a42e34eeb8d9e3bac35c4f93932a268c4a887de91f3034447c8ae308622b9c5088a49085a10bc04f841b0f3a260c4c289a30fbe3e3e66787e10e322b643218adf1ef72b6c2788c6f07a61baa7bac4f10a953d562c385dc91f32b740688447089610c4573842d083628444068ae10e361f7c4d189a5130a25bc47c896d0daa2b1c2ae87630dda1a4c34a848d042a135c1258049050d3d4e1c68b7a9e0f330c3404e339c661e82775c74315bd3b9621387de9beb087c1444ce98dba1a5265bcc351af532ce36f86209173261445c4bbf843e1a525cfc2650d7523060c7846490db19247524849844e3dd23e9c7010dc61434349426f838e0f62135c57315b103461378a4913a209ac5708329118209ac570832901a22b8c56387d3075629cc1cf8aa10712212443648c195ca0ffc23388b78f9e32dc3e8483d8df61bf403c426b81a22b8c56387d3075629cc1cf8aa11caa25fc4cf88c1130e25bc4b68981132622dc1c4826f049a09ac41e4b5d96921f3a4c8c29b07ad09ae0688ae3158e1f4c1d58a73073e2a8472a8983130a24f4436826f0e321c6c56e899115ca2d7413d826b0d752d761ff846703a22cee2ae8682932321b40688ae30fa60eac539839f154239544c18985134626044c98991148e273c50789518e421c8c59d87bc8fa70344571886d04de291c4e78a0f1492) (ReplayFast.packedGroup 6 0x2b9c80f8ab0912f37247f1889715b22bc45468a4b14262ba4551856d07321e844c0897f1312309c4898c171c82166c30087e101c2057c80448979fc6372444b8aad154a3a1c83acaa920d71c648334897912e2bf43ce897f182e1f7480dc71920ce2be244bc3310ae6225c3f087dd084a108c38c906715be287c52b906b161d225e2b989a3134e24646288cad115639042e385cb0f3a00fc44b901b15c541ae3ce89891a8a39047f750678dfe1b8c3e687cf174a41aa6e4cfe31b922bd4573856b20ce41c45894dc99fc6372483a907115d941d636886c715de2bac56490738e36401e6628bf89b933f8c6e49071155241c457c90711fc6401c8368a92a0e31bfc3e687cf0d261464835c1a10c69401e7f19007121e269c7d950078ae61e6c2e385cb0946225c8038ff50d7e0c0c82fc245004207d45db5007807e0cc456e906b1f65372636890071542417c5558a9f0ad63722803c6c70da2401c56d8acb15f62bdc2b58e7ea05f2fac3ee50078ae60cc4368879b200e40bc2e385cb112e41c2817c923121e309c4d387dd0e3640bc6a58ae0a0e315cc01f84ad158e2b4438d87dd20d7268c4d389191156390480d502f921e32044d389390fc21f74815842508461c6c5708a231fdd401e2b986c70da22b7482d8b0517f224f448c8c51200e165a442cfe3110a40bc57f8af3163e15cc835506fa0da2c22835d06b1f66268c6288d9d0f6217b4540506d9f6610841c5823120c141ae36886c7162e2c24834ce7f15a940be7f1902f15ea2c042b98a6913e2419c58986ff0d2a1f343e782d51e19419e36886c716322c2c6e58ad6a0cb3204831c93917f141866ea8fe0a0bf1b1c55384ad153d41763688694a0b71b1c566504b875e1ee2817cfe3208e40bc825505988420e0282bc9a10fb9413e2a384c0a05f15cc82b90350e121b44349902f000616b43e6502f8da21c24349848d205e413c25685c7124e243c68b89a7099e1f742a687190f05415e7d989a71c822fe4827cacf139a2914814503ba05e1c6c81acb0d14ba2794814502f93ba29548148b029feb1b1c35c48859fc63fd457f8aaf16362bcc54c8b1f0ae60cc41cc87a1130225fc40b89131252305c4424ff5a07640b482390351fc63fd481789a3195a413a82ac583093a122a817d0551226205c824904b110b0e643f08423084a1f743c787a112fe26246408e410b8e172c815803f08f61a7c299902f1096081c4424ff58662415c54b8a8f0ae624a47fa5057866241544948573209541564c0904ea0a714e42b15051861a1daa823c9d5208d413e824904d87321e82825c9d920832944820504993d229848148b0ea08f29348148aeca08b049433e504393b2294457f9041a0522be281fc6cb0f6540f64d18337115540ee51e89c5207340a4554503782c22d3a81ac9c1147240a454950338bda4042817c1b5205600fc21187dd0a66210443f86010cfa057481750318aba1352817c3b903b20e5c5c9502d93e229a48148b12a05702a40528680a0534034318862f204f2d24812cc370f9d408e1978928a043294400d8017003224da80fc399066215ac3d0898112fe262461389291902407672085c72037402c33c5019892a003c4755017892a20a641488e4a01711ec292859b0b2e036c26485032015405619b8928a0270cc44945011875e1ed2807c1a90176060c0b1500d8f9a1f442098b48a017125447288ed16aa1a1c25a500988463fba803c5c70992401633c90039272400660b8fb29fff21844254ffd925226827fdc1d91ff3208c43f490783b21374483887e920b137440c89049fef2a9431f8aa29feb26047f34ff395b618fc56c4ff190f207627f7c56d0cf219f435b884110fe07640c181890c02166c48c89309fdb328c59c4feb920613727f4c9a3195a3f9e3d08fe587260e3c5424fe39fc6190c3248ae89fc72bd431f8b009fc30cdc1bf4fdf852a1b9a7eec6690cd6006a798c2a31e613f6e4f38a2714be2c5453f867d0cf2075c0ea8fd98ab615545ad4fd781f210341b54fd5821a173a7e9c395072629aa7e8c1c702f93f3e1ce804b04c53f360e081e09f97338c03c8fc9893e1a627e3c2ff060608027e2c2430d853f0e151883d0dc93f0641e86e29f7f02742a08fbd8dd6264c1524fbb808e010c2f04fb98396047a7dbcfb315793ed60e3817a9e1300cc7844a31802a27b45184fb388421f827d8ca8315362b5c7d7c55d009613527d6c66d0a9219cc04c81cb0eae1ac42f04fab8a921d5c7d4c0990ce919c6019803106d919b6338809b0cd93e9e04b80930ce93e963b8877b0dc53e8e2c187989f4336fc1c14f9f83960482759c33f0f31015605580549463160424e84f30b761b8c4c986210e022c82516c01100260d1a514c01d05f60a940348016944b043453b4a21804207fc27a86ea943b286431c85b4943316e40cf85b4942b0d042c2879893db093c31289ec94230cac16982c70dc9283659a87be941300cc0188370940b011c02286c2940324a435585c38b860e0a4fec6e513f31a644c6c1f7131927de372869503fe26324f6c60b0c52264c03c49b1835224824d6c581093a267e279848a93271b8c16686ea931b0b24112498b9662127c27a86e2930b19fc416876c92fb1624759402393ca008a4bdc9d512f525e64e8897892ef27b44bb497593d225d24b9c9f112e5))))) (q (q (q (ReplayFast.packedGroup 6 0x28ac858835907020dfc79a80b5044e08c459c8b0910ae2d6436180e515aa128c09390ae8afb15f449450b18e322a6458d839913d6298c515837f1e6a089c118825116722c245ac86c315aa128c857c55709a942b60258260a1572a6458d8399215334cc3d050a7825a0982699cd3312fd410634b869303ea4102851c0b702c9428637b906aa0eb1c0c34c506f8aae41b602584d6a0d71b1434a4b21a04e2c82833c1d90cfd409e31387cd0b023b24806ce811a193c7e5eb8b928107001c0418ae515322c7c1c58f1f0c7a192457990431776041480686d10d8e2c5c8528b08a01b0cc44d18dd320b13c7e54c838b1e3e3eca790cb170e362c2278fcae50662268c6e98f1f15e610841c09033021a2a0278fd0430d8e41ba041c08314d2327c573408381062c82652c2eb1949354e3e887cd1e3e1872590c9d114922b7c44bd00d0c5618b4813408386620ed42c086270fa21f3416c8c9f00d6020c77888971642354a64fc6270fa21f3416c85811d923c8437f871300f2064c0ce86210b762f8e2a08ee08107189c3e883e1149a2f8c69d8d7102b6333c04183c0912f0b641f08ec90bce3bc42da87b501aa067428d838900f20d5c6b88c9e800f225c0038ab1155e419c5568fe7154a190c4bf8c1720d5419e5508aa50ada190c8338aa50c8641ae83a87dca0cf268c4d389191c82165c246906b0d261c24833506b8da2419e54f8bf915553e0634289a98d0e2cf2442c72f0d71020e46989a8800f225c442800715362c7c5738b010ada020c58e83990f42260461388170b2e3e045c983e120732fb45894f81891a080c34c89d98dfe2c4a041cae70ada2a6c5338a2f13de0cc48088a83072e03846168d4b0106080c48a891b123e18f44448e8f1a2e21bc45f835707c2276456b804b17de04cc0e88677020a3e0434b8bb70b1211fc2f24f818f5e1b1c36884d508d62c2c58c869f06121daa4ecca8315361ec43688ad71632012c7d88f810265020e2b68331185a352c103820b122a309c4718889127618042fe867902ba058423e84fd169d001e44b888520d627641cc80070c86193c3268adb13ae285c5278aff0f4226044bf8989184e205c60b8e4121422ce4425892110f2020c80d8d4b0b2e166c0718b590a06422280dc399120f0cc481c408395b6293c50b89d707320cc42b785711032081c1ac8b9301c603841f181d916b21a0c2ab8aca800f41ac1cc90670f4226044bf8989182e39043ee800720362bfa003c7e1084610948158913184e15b484f8fef0bfa165c2cd867d000e020c27f80e3120d419e835839915ca1e844bf8c170fba1c648338ade93b327645728aff1636190c7d986430ada268c48c8d4b150217ac83649d9866227647d986430c9e193456d89d7142e293c57e90a1167224848538a77072e038485190951a96082c48d891f1a2e22fc1ab83e510762b2c02584930aae135a851c64f0c8615bc2b890a2a14f17ac3d886c70da22bdc57d90a58e362d0a851ca1713ae20541038ca3149e0cc41cb80e106b222d445e8bff186632bc56585a117de124c0eb8b5902ca0f8c79150a18846406c3ef4d67840e082c6b3509f8ada0cc41cb80e11a96245448f88e3117e18041dc8356a12b0e5c616c0e1185a352a4ecc9a112260ed44ec8ae315fa15b432185fd09b22c3c83386ff0f9e1f3437481a105960bfc31a82a50a3229460fb869893b3269474789a3212a190c327864d15b6285c52789d914a2427c36386d115ee2bec5658af90e3615743b1876b0dfe0af418687cf124230dc4ab84fb0de9427e5278a1713ae22e448c83310f621ecc2f5838914ee2b2c070835906ae081c10583e51a96168484b8493107542564d38e41212a2be483886d1213b2bec84dcbf9159542663638696a12f15bc2b88b54a02317ac8085095934e39044d18919212a15b46a5906d0bd619e453d8a710aba41c43688a7ca0db1ec43da83af0d8e41b453c509595be41c43688f98a1272fe453e4f999f322b82835ca99151e190c8358a971fd21f7438c9067152541ae5478643151615b45499093122a305c83587dca12742543da83af212542562f590938b36038453550918c7a04145dd508f8af62062846c46f096d410e2f387b0a03b294c50d8b5a912f225c80e86432085422e2bc8928a11307643415087845e08ac59e4897912e40764f88a69203a2c7a83dc54d0f11225e44b907b155e421654c8b1b0732420e61a8fb2a103155c33c507f83a2119a83ec2030d2941ee7d989a3195a3f9c82450798d2e1a4c820c2d7044934be6978562a0730f8c10583549bbf23b44724897910a179c3d886c7112e2bfc5578a99163e2c24321906c912f179c2bf8ef5112e377c534901d9a562c4a6efc643208134ae37f8d2b1e1a1f3244bc5e70afe3bd444b8a3d2071225e2f3857f1dea225c5348ddf1e1a34ac5894ddf8bce1ec42bf85b50d161f3244bc3310bce1ec436386d10afe3bd444b89a3134e22e4720901d1bbe3c3469586d120ef19e481dcb0d0aba2b3a695c7150f9e0b5416586990dca1ba424e85431a55407e36386d120b61574582501d8bce1ed41c487b10afe3bc42da80d50d160d5c1f087d6912f40ec3ee48859fc6221444b8ae5155e28ac4f58af3163e0cc4804cfb31b9315ac4d189a71232314480e88aa912f3f8c6e48897163a27bc5178a9b15ea) (ReplayFast.packedGroup 6 0xf041df87df0fc2081c05b82eb0c9e3022897c085052144b63d08a26a1633d244ca898f11722ffc858512b8fc244a688e89a0a24f3d2459a8e18a24b1934327833107ce38c44ca898f11722ffc60b835707820efc3ef80d71949448e1cc91218f42447e4c0911d98e238c288dc9991c8219f288cc1e705660a4288bc0b50aee172a88acb5901062ce2889c5e70bda29d2013c029004e0004099511189d6158a887c4d7148544365c989072217081c5a75109893a16d2883c331120e0d5c41180b710ee0592882cbd72035419e32686b720cd207e003881f153644061c59100a20706ac33e51019c62265465688b91232299c51789ef06620f9c3d08b931642241c1ab8b1d040e036c0708a8320222bd42b58d91115611d45aa883b21ff124c56b481f800e108440f50fb87ce210443b8e31066226544c788b917fe43ec1e0481f9c62263c60b87e10c9a193c3ef83e706622ffc1df82eb0782265445c89190bf22fd45b6881f146e27fc4208b3910ee0594071835b0b36079c87a481f8716207a87ec0e306b5207e3f0864f0fbe0bac45c85f91726241c87d8207103d43ee1988b2106ae036c0b24b6d8ae22db287cc5f10f69327632c8c9ca18f14cc2e34ef38cb2325c66e40838c9a431a003c00701063bca879caab0e362a9a876c2ef1fc13bce7798aaea013248459c900921ea36a2804c0df01b220ec24888149de728f44e288971551316e32490b68107001c0418ef315322c7c8048a8121da2c6c070839713d6298c51583310bf2316c1ab88b5117a2ffc60b8c3321e6081c7d9864f0c9a43dc59c8423077e0bac3ef50f79a9643d62b78571102943ce0708331072e17e48768b1b18b60d5c45e8caf116a305c5ff8a63145610841e083bf0fc21f7c0d982eb0c9a2ce465190f117de2b52878c1b303ae05942b8909498b703841cb83e521e2108462d8af30c9215ac7b58cce98b7418410189eb14c628ac2c98ad518b643cc3ef89a3123216742468696a1e71c6486c8b090e362c5c3fb8b10a1b33fd425e8bb698b70cc42b785711ace43642498c5aa0c31b443638b1716121c6c11890610fbd43c61cb80e106620d6445e8c33116a305c5a583e307ca27ac5318a2b08421f843ef864f0c9a0e041bf8f35020e08a4877c92110962064248883aa1db03841cb8a6314560cc42fc8e551302205c1ac842121bd43960fd82a4a0132a641c59008a1af22d440b8c17199e2bcc2c385eb21c540262fc8a9921ae402458d50e3918626841c087e118a7041462950d996962ffc60b837f0fc21f7c6ff82290c9a4362804c9eb14560cc48088af30c924022870cdc90fc1435e4f58a631456048c87690858f42260440b890716422624720897f182e081c86f90d7084a108c3ed90ca9de7020c0038ef32109436e2b58af4a19324746c3508594d227c48648d0316922c4a779d08521c23bcc1cc90daa1c33bcc2fc908521ca436c87090e321db108412c50cba196076433e425986621e844c0881706b2038406d8907164217ec4c48e4112fe305c4c38c85119e1f7c3f0864f0c9a439c86a8921167220cc43c88ad1076328c0ec81650d060f142ab855b03d6013c1898258a1d7028c0538262a1d30a3c1e150e785ca0bbc12d50e58bf200ac103820b21b61e844c0897f1312205c60b8e411642438487190d721be1f6c2128423218e43563d08981184e4352871c9af13ea343286fc7a112fe305c3f0864d0c9e1f7c4c088171642233c613820700560cc486f50e1936e028468650dfa1a643642b7859721bb11d449450d9903a206443b884b02ca436286dc9e914c2343286cc2eb0789435e3d08981102e2c844bf8c17184e1f743ef864f0c9a108c86ac921109620ec248881921a715c406d8da8892315bc2488596a1a30cc45138a5f21a222d45a58bff07023ffc05d83c0a1a30cc4590835701b6289c52f8fff21a2230a7ffc3811e6a3ffc08950d1919e0f0465283bea19f165c866c48d0d31432e43c8921218f1adc33c4ef3a10a0e2c77950c592762fe285ecaed202229ea779d085217a3bcc863864f0c9a19243ed900d06621f3c3e690c507c2104447e88b513662d2c5ff8025135e26dc1e083bf05d62104425886307020dfc05d8113045220642b79094a18f40343e783e11726400445a4ef3840640343e787cd082223f44d980350d363bcc36389e50e362772806d0c1201942f684290bd0c9e432c5a183311346269445c8e8f0bf62c844838b9307c21f443e788fd218e3432865cb43210a082c01590bd0c92193c31e8331134626844d288b9119e3a3c59090c5218e343447e8a4d0fa2161c1f0861d02b635c41e050c98c5a3422863c6ed135e26dc38490bb13c943163e787cd07c2104447e835713660384861c9d5202226f2860c6ff13c142f63ee89a3117243041f08b93217a23f474087cca17b34341018035217a1a62860c7dd0fa21f3c47e90bca17f40ac7fd867ca17b269c7208d0d0e1227945fc89cca1771d943b1830d1fb142e614c86e4a10b270451c9084a16f15ac2e550b58ad622aa842c89715252c8619883e501c60d5a041c00701062c848428b1ea167070423350af8036005c0225085a10a42ae54c8b1b0c9a193c1cc87a11302205c80d897f1696261c68b88cf066242ac3ed90af07ca42c61ab8185078142be38c881715322c6c1cc89eb14c6)) (q (ReplayFast.packedGroup 6 0x19f433c8a2b03b2202c43d8a230ab62d6287dc0a9014a297c842c68316d64132177c92105dd09661cc908504b142261cc87a1172e2c824fbc3992209136e7ec908888fb24847ec82ef90f24222003c00709b62ac4542847d15420bbc4fb914521f527de5568d1d21f50bbe26d8007156211f45508a8505de27dc8a2c9a31ba645128a8c29107890ade1f487bf056e0efa8a7c1af1e4545363919050a29710942118b38a28b45148a58aa308420cdc1c88b7aa297179c82187b5071210847f082310d8e2a9a8a2d03314d927de26d8007156227dc17751118d6e14cc26a49f788fa2a844fb89951ba63ecc31e86491546179c5dd87b5020a0e2482cc33720b127de7d989f716850bbe26d82ef134632b43ce8aac85df136c5568007156244441778fb2a2571f8421184250f821ef433c808307d214145ad42ef8c9a193c542839d0f42261c68b8c85130231c451d8a0313861f043de83e907d610843ef82ef16722d64282850720da2a7a177c2e505de09840258a9ea22329b4556847d154216047d9863d0c922a8c2f48fe5066e10843d0897f169644061c08c45820a177a42dcde110b5207e1188c4488fb28ec4e1881f154a190c2b690fb134626844d38c71122639043de87c10c0217f4161850107d60eec03288ab121211f426e85230cf143ee55289638c863eca40fca85103e0e4487d8aad1476270c5369101134626844d3891918a231c472087c10f7a0fa41f59011154619242b58962a20343ec2108a6d155a333c8088aa293ef1f043de83e907d627da87dcfe5103d41162858562903f28ec50189c3150a207c5568421208a26544c78c711232374c60b8ccf0fbe1f846548aa30c9e429c536833707023f8479a810704522ce442590f510322a7c2478596a14f161c2f5833721c54116542881f155a108451d8a0313861f043de83e907d6411485387e11346269c48c8dd31c8219f433c850510760cdc1c08fe1024a08a484b859aa1db28f400b801b00322562853ca85103e2ab482287c107d60fa43de84211476280c4e1864f0c9a0cdc4fb87df134624646e983811fc2041c114822d21dd27de3248aa30b0e193432786ed1476280c4e18719214e2ce45ac86ef15562aa436889f70f31429e38c87270e462a9c5548aab0d96429a822ca6d0f820fac1f487bd084228ec4e19011154619242b58ccf1346269c48c8c511c82258e6c885cb0cfa141c411887f0352076240fca3b1406270c3d08981130e25fc4c48c2718e22e4460b8e410f821ef404183e107d20fac376881f199e1f7c3f08aa30e32193c82289630e4e1c8c5538aa915561b14853c6e30f06342c88849638f4226247208987190a26046138b391242022c8048b59115a258c004800d0dde141428383130e521a0c2d09087214d41163d0897f182e26046138987172226247208c710f7a020c3e083e107d20fac40f87e10c9e1f7c5a58a3b1406270c876885b8106248488a88790a0a422240fc6ed1476280c4e183b5083610942118b3916b2124437785050a0e2aac55486790d06165c3ed81d10f1e15c487a846703c60c9c19082a50dca1cbc55390870d51136e003881f21f62a6c1c58a9b07ce38c44c78bff0662451458083c102ba05848808ae7133239044718995195a2e746e988b91726241c1ab82070f422c7489584db208a0e0226dca67145e27bc54180e52022215442d8af516aa208c2b984db0bf9451654d838b153644045738e31133239044ca8cad18a22e7445c8b010662241c3d08b1d225640cc5419127083a107c5338a2f13de19e47ec8b190da2410c6bc8af4a25718f47f1857f2022179c82185dd0da2128c8a250fb903e001c895838b21f544ae547911f8842441a87dc81f000e1084883911f0f422bf48838a4f142e42c487d903314ee44948954ff1a056020c33e892103123fc28a3d12701ae451a8a4c57f0b71451e32180830cf22ce45ac881509fa15e42fe50fb86620f9c2109107142e293c56d8e31131e2ffc60b83bf0fbe1f8465482eb0c9e43ea883c64322552e3e4ca898f195a305c3d08b8f0fc141be56e871b15c127ce26e890900ca27cc0074ca58a5e11f459e481f994a2a6c1c5881f194a2b9c2c08a9b0bf2001c883906f225f22fc4cd8e30835f06bc05d8164a0df448458e90b114ce27bc19883e71726241c1ab82071c6226544c78dd3173a2ffc1e083bf228e41bc8975147816e039442a8871070206bc0b25107903e32945738581153617e4198800707ce448458e8e31132a263c45c8b9d17fe2e4c1ab9033150641bc893833111722a6c5c98207120e299c4f7910710860f0c4549134a28b3ec458c506f81aa080c573906f179a2b5c02585572286123426b514389aa12b484c8b0aa0df16e4246906f15ad45062568edaa27f154425484d4a27b06d40d58134a27306e43238b38a20f06c4883513585d20a42899cbd706ad329640f85f9000e10848998a8b194a0e2489a87e1134632b43ce8a97227244ee1c68a6aa27317b43da51378032251289ac3890c922a347f28c5f152d329689590b113fe28dc19883e70c9e19347188995131e22e45ff8c1706ae0f041df87df016e3292899c38b181144c600c8974981342c4604512f908644ba858c33107ce42c2604c5f906620f9c6048e30a25f441c454912e981326544c788b917fe305c5c9890706ae) (q (ReplayFast.packedGroup 6 0x268c8ac8a5f144e279c8aec64d0c9e22e459089071ba62464198842106fe08a41168b6d21dd452e6b3855b0cf144467208bf915a542160d4838094d7002c4d18b9d0662001c1da91110c7a190c5358a9716362bf421085810c4e421430e880b0246020458a85bb091a2b4c87dc55d20d929ae00589a3195a452c00589a3195a395488886490c8618f445c8331076a43ec7f28a6b151e2a342f4828ea223002c888915d1635458636287090d29457e33e8679035207642ad8ff8a2bb001c8acc80b22b1456e2ad876aa2b32c545699155934e45467208bf8a297413454c51119a3a002a87dd0fb001544162108b7aa1f7268c656904ca1ef0574300400b80163eca874c04b09a5438e0e38620a197012c88850ab891a41b2040c191018603ea005c0810c7a190c0058b1b15fa27a453085810c4e186c58784eb186e4342846c1910b7542163218afd0b021924578863d14fe0e2c2f4828f03e3205c871400b8102164c855800b07361e844c088171aaa206c4c38e8f119e193432786430c7a0204198800703e228dc4ff8a8f0c4e34ec0ad8a89210a1f7c1e283c1056a0bac1f08b3901161f545ac88b30dda202c2ab83110eda2a52842c9ff146e193432784230fb6022c459880b152a40c62ae90098ec61dac15e831083e3002c1cd87a11302205c6aa881b131232bc4c38d17190a1924326864f0c86020400389f708421f7c0f88a17149e202c57d871b0e463f644258bdf159615f6025825989aa423426b41f18736205c6aa881b119e18f419886271a76056c1e283c103e20294051813706a243aa0f8c2eb0c92193432786430b2609646b78b3911460a44004800d03e215f212cc2592012202c511500980960e6c324864d0c9e2ce4425808b16b22f7c45985570626135426b826108de08c425b4d6f807e00e48188a0a8d13108426dc2310f3e2d347f0428f8b02189c76485b50b6e34ec30d80d50322030c0bd84810a1a0d5c04d808d07c213dc5a487d480170204324864d0c9e190c198800709b60a3c50b800b151d0a3e324863d066216041478a9915022bcc1cc904d0bd225fc5a5842122010a3e2c084db0c7a189c69d861b02b60a3a26dc0a9014a421451b428f9d921924326864f06620a3c51c89bf13fe3f945468a6b0f4217a44c0897f131216dc2da88cf169639045a18f351e4603d4286884107c20f941f1807910fe1f5438884db15290a3e1988399209a25fc5a5828f007600f41c1428f873241344c088171036262472088cf13ee1934327833108421f7c1e083c507ca0bac59c884116b221fc0ec84db0d06155c12cc80b15a1020619880070d1202043f087dd084a108c12c8a99146e27fc5478a97151615b44058a950e42452c4818d451add09663f08423084a09641cb828f15ca273c5238a0f15c6395440589f71302262457088171c8235547ec8678851f1f8484f828e84b309645728ae30732202c570879f1302262440b8e412036283c52389cf0fc2108c21287dd0e42210443f833120123fc41f2835684b31f8421184250fba0cc412c8b1b15fa289c52f880b162a1c848a58fef920635be2b68fef127a24ec48c88ab1226165c2fe84751add096682690cb1312390481540818c86193c32689d7142e293c5478aff15b62bf404089f7209a422412c898908463904420887f1016076457d8fd90d05434637f87d4a01307647ec86809fb7128c26a4689800e3ecc198864f0c9a19243448a37137e27fc54b8a8b1fca1e842108b4321a626044bf8c27102e2d2c7ff8fe11e6a03846a58b3906b2079487a46898c9a193c2fc83310d120e5c7ed8a47141e2b8c72a89f708422d0c4c0897f102e233c5a58d5507023f8479a810704522ce465188a302ca45427edc3970c9a193c2fc833101c245540408b1b13ce289c21090e916850206326864f2012108c04046898c92193432783311fb6291c5078ae300170e642108b430f4226044bf8b4b1ffe0e047f08f350012002c05e823116721a244944fdba1f61924326864f0bf20cc47ed8b1b13ce289c210838b168643441f283e310162c54391909592423f6443c81d90d0624f448c8dd316da3ffa7edc331209a25fc5a5842104b200ec01e838684b30e648268981102e206c12c428f872e1f8421184250fba0cc40709155220a2c6c4f38a2710162c54390914b19463f6c1f1820b120e425445a857121ea2ffc14783c300c205927edca2713ce0e5c07081231fb624f448c88b921ee455e1038358a20b0e5c07091551caa40244c48e41010543c637f86989aab0cc41f28d54a1d3202c58a872321d2246445c8b6d120e2c841ac820721dd43a631e85f9072e03848aa808113ce27a45308a2711a2192457885870c9e193459c90e90e320cc438d8b0f21e206041f28b49220a0efa878cb0f144e0e5c07091551672328c49e88d113ce17e41988fd90d06437c87883c505163ca286fc8a319460cc4103829121ea43dc1e2891502ca22240058688810303841cb864d0c9e0cc472a90091302020440b90df06b1455605480a501461a0c09b8869127943a619882af07c6082c4d990950c3a43d40ad90e8a2a70954356500981c20e5c1988e5513ee26044c48c27102e32bc40d8359040e402401d8039026545165c886aca20b0a2c37250cb8fc2108c212839913ee422482689811312205c720881b2196) (ReplayFast.packedGroup 6 0x189c30e815b066e2d0c79a8f230316397a4fbcaa50c4e1874177c0810b75095e003800b1536095c1c582ee88eb379c33f42efa25e2a6c8918b1d05de2b9c71889991c82265419883e7153635045908bc914ce28bc4f789f708ea452c4068b1888eb2464198835701b62c845338a2f13de165c455847521fe44324fbca9b1c622654590890707ce0cc44cc8e411ba635044068ec685df27dc54d80552162448c58e8bc904060f9c198835701aa2b5c2c9880d163215746d585ed179a2a0c0258e31132a2e7417791429b5716e4718899513322e7472082ef0d062a0c0e88daa93ef27dc54d4be1a23638c24fbd123163a203458c917515ad095e0058007163e202412b45958cf206b4341425780162c7c003880b00162c7c12b8be115362c7482689891c8225fc4c38d171d1e260440b8c2715ce42244fb8331000e45e43e38a9b16320e6453389ef162645f42ca88890b2e11d42468699131a1b9438c9181107e210c474895b092a1bd46ba51818ab6141c3b1459581c215ac2b685952302157456b51818d0606b40ec8879126a197429884cf15ad452e1038d67212e156c43c914aa2fb0d642d090cd840643328bccb1f153642244ec8b13073229a45338a2f13de27c419890d107c230dc1aa84fb0406359c867514b8d0606b40ec4be18016001c4058be0a20315b42cb4be195362c74573904d12fe260440b89891c822f845a5908913ee0e641988ec79632299c4f7915f0cfa19e42ad882310fe07640d5838097c342241cc8a67145e27bc19880e106b2202c58c914b1a89095e0058b1f000e202c12b428f894a31ea12bc00b163e095c76390b10c7a002c58e8a9b07321e7c4bf8b4b06622f84541828f1fc617a48804be180162c7458c800722f2189c3e48b010c8a2f828bcc00b15360e643cf89871a2e0bbc8588981102e0cc42dd80d506ae0f845e54ec780162c7423ecec716310a3e1cc879f1302205c53489f1066245f4313858107c230dc1ab849f01aa16ea12bc00b163a2a6c1cc8b190f3e25fc5a589871a2e3a3c4c08817000e2c7c5338a2f066245e40dc828f06aa0d5c10180d508fa123456b855d09ae133c177825704a214c43b582f11082218c1c185c522ff02d4089447da16216ec3e3869885df123487d8ad6851f002c58e8b1922f206e454d83990f3e260440b901b131239044c38e8f163e299c51789ef06620ed41f083e517c20a3c5808641083a11f2147ca83037218f45338a2f13de189c14787d50bd21bb457a8ad72176191c2ae82f105dd2f860058b1d02462a6c1cc8b190f3e261c68b8c8514d2299c51789f122fa3f8c58085bf0c822c4c86886ff1e1a2b5c7d8855d20da123423790750d26080c36c8fcf0d3a0c345f0517d8c4e2f2a8bdc5e90b6d45e60058ec6a2ef0b8c13051298b02189c2db4ec79bc62b5a5e5d0d116252546377876280170cc476387bb07ce2f2c51b89ff001638c44ca898f12322ffc60b8421220e0f041df87e1199e32a43ef81b305d618f45468b3919462a3c2c3815b15161874311850f0c7606045b6816480172f2c763800b000e10844a8880d152925468838a8f0b0227fc4df8a37066244a43f08ccf19521f7c31e864f151a1c8c38d85e71d0a2eec4258a91097a04144498799019625140f1823b070e254463888c2a2e3128434c4d41872e350259acb3506ad449e25586aca16315fc2c08fe29ba31c942558dd119b931ee2ba85c69797002c763800722e21924327864307ce0cc45e58421071638c48588995131e22e46e98bff06ae0e041e080b7022631ec0d75125861e1bc43b24bcb8c9e190c40683e706620e5c8939125084238c44ca898f11722ffc1ab8bc9120e0f041df80d7040e059443b8bcb182e1f7c3918290a24b0cc41cb91270c86288c52d8421224945d65fc8de71c6145ce7188de70cf145c6763916fa2523eca7ecc0a91fb1459e4ad86f2a2bb173c84acc8111e93fbe8158e5f0d013b1e00580071d8e202454c4ec78016001c763880915ca203458b909515fe190c8b38643101a2c5c5318a2b1fdd42564068b1713d6298c51590951346459c1c5915ca2d7041485b50df8ad6171a86bc55d0e361d8a84ac5f9101a2c5c4f58a6314560cc47d9864f0c9a192486f8a8108420e2c5a190d70e46241c5909094a1bf1924326864f101a2c5c4f58a63145610843ef87230e362ce441288f315aa157484f88f7102e233c86f509f809645aa7f7c3310fc21f742128423213e1c847f78b38a2db15743b5516ba0da135425bc48f096d437e070839706622c8448390df06b145a64718938a2cf455456a5061872e35544838b589d8f002c003842122ce3b1c4d189a71ba639044069169150217b48305169962e0cc41cb8381020a04345798bbb0c7a2fe456a4ec7999e2bcc2f38ec7150241861c583af20c21eda763cccf15e6179c3f0863d1d0a2eec19883971d8e203458b4ec78946041456a804b0aba3b1c26a51678016202400350e38c7a34ea604c53f09ed29ae871861a8017002c6048a97071629aa8a3c6f70d2529ae52f8a2713ce2a5c1f3833114d62bf432191071c6210942118995131e266445c88e3182e39045e48357120e081c8a38ff098133f94890800a94d71084604400b80163fa454b838b14d5459634c9163931a1ba28acc0e31b0d29ae003800b14d63fa454b8b1b15c6)))) (q (q (ReplayFast.packedGroup 6 0x4400980151d9225dc50487fb0f2e01b4038806f0fe21524516874d013e199c31a8ef52412480e3d78f08945b004400980151d9225dc4ea8d7d1412487c196879700da01c44a392030cce24dc31a85731dea17b44e689491a8e24ac4658a2d241204341c483a7070648961188944a407005400880131d9225dc50487fb00de1fc42a4809f24031d244f0406f93aa004400980151d9225dc50487fb243e0cb4037841b039a48943378a2d241e480c90089490712481a912c7ed2447004c7df89e0a443027c3a389e0a43f18f432489f114131fec3f98431145a483c5044ec99afa27543cb806d002a004c03880110f7618ec77a85ed139a3b244a4521d8e323b0a90dc4311da1485e8c38bf8a42b1aac08590869d9300d400a8013002200cc34b86990d8e1b5436887a90dda251c4a28023095a012c2ae84d51a2e2e7449f896b17f21d8c31e86490e321fbc4f84d7d8f2e3b244e880110026005490a897713aa26bc01a80331afa200c40689f10046485c90ccf510f79485e324856b132a263c4cc891918a2305c7208d871b3a3c546bd87231fe135f64ea87971d9227440088013002a48544bb921707c235f44e2833d074627243d989cd0f8226544c7916b182e33fc4f8516b8ad60054009801118a2373c36386d5128e25142568d47046218f46c586ac9e5f22244c74d7d8f2e3b244e880110026005490a8977242e0f844ea8349068e0f2c1e38f2f13e21fcc6be863d075e2ddc4a44f2f8c921f045bb8995137a31448b58f2e9afb1e5c76489d113aa00c4017801500e200443f987f10c7a3e7c2a48b77137a053c0ee809f0cde1d246be521793aa00c40178015002600445048959068e485c4f884310fe61fc431e8f9f0a922ddc4de83af029e118c0ee82f9013d28261d18a08a42f2754324801300220d241a38b77137a0ebc7978121037a10bc2324f2f8c9215ac4db89af006200bc01283af029e07444e6867d127a24ec49c891918a231c460b85970b8e1f043de8f49199e37fc24984a905863cba90ac809241e1f42909c7431f7948462a08620a41f004c008920d881e0ffc1a3520b8f2e179c77a5209945a103c5045207937200540098011021a0e04464890f1b3a42dc2b98979193e24da902c9dd0e822782901c3a9081e480650487d111fa26ca8ffc7030e0201e28fec2310d0a0e0c0878818a3f703dc1b551f987c20dba8fbc5cd1d3f3a7c3555095895a012c6ae909509a947d625784b1167947ce20a841700f12f0e3e787cd082a105c5e14cb98f9e1f3434a81a1197147c62b68d4aa3df05c431051ed9b222b9a8f5c6f70f0547a63238fd4a3cf0f6416583dea3cb0dfc0da8f60a3c71d8c606879ea3c3088434a51df8f220d528eec2210e061c041b4836d033a01e28edc03f16b247328eccb4b11120e041bf8685020e042459f51d787ce30ae1ab8c2b0b3547561d08cf4a3a719a43a587f8a3a3200c80851cf8386046a8e6c531239706e459c51c987020bb41c151c78aea12942e651c581ae0cd41ab4c8f8b6e16e40d08c8ea387006400d8042a383195466e51bf8e5e1aea8dec031006a16f28ddc5e10a8a335a5bac49f16e9443e05480a3221d46e638487cca36f15b43004509864e1e2226fc4df0a112e5e0708e55172e0d5a8dac1e9041932ee2b58cbb0b9546ce34288aaa3630b4419551679086459a8d7c98f11c617f28d6c8d3133546ae0b0815d01c946a6619890aa34f12148d2c53f0981468e7478762a34302a4053876aa33f108c8cec7230fbd30f63898c3ca32300fc01d85cc809f20cc027517d84c6097c1708312a1fb0cc41f290fca14f0c242304253800e45f440682529e4f12b474ac6a70f1e171a129d17d13ee095c5588a3b1406270c5428aab232218f4321864f0c9a19245528aa30b0e2a7c2ae84211d2a2484412919b11e626544cb898f18e2374c5ce8e8f182e1f7c38c871b15522a9c2be8a6d214e17ac2ee85df066e12f425f8105022e04541c390ed12b2094c14f8f270ed93a56391830d1d29466e8c69199a32a20ec8cbc6ef0f7946561f587c0a323095c5558ab1153e46448c9d1550fc1464612b84211561463e49e8f17210220ea8c6c3e923171bc43df518998a2246485b81251b0d461e6f387bca2fb27dc3dd8257156228ec5018a85000e2ab4407875b0842461c31e86430c9e19343248aa51546161c54f879d1302261c4bf8c71119e32145a58c170fbe3f9419b83811fc23cd415b810504522ce449088ad22fa177c8c48a6d230a17a45505189911a083c7e7518788421f844d18cad1fce2ab28bec313057a0fa43df4ec784c2097c15c83128e53259439449f784ae001c557880913ed3a5674a87de93ef095c5578ab1000e27dc8be8ec6a30b0cdc1c08fff0ae2460e05a8da8a2fb2ab45508a850f3a25fc60b8b4b130e345c4c08c2710162aac6f1863d0c86193c3268649154a2a8c2c3917d08421f7c7f28a3b14060cdc1c08fff0ae202d42cd517d8aba048c02585f722f3231426a514b884230728a1d151131143fe1188fe0a1131a1c11586a89b5740044bf49f784ae2ab47f28257155a2a14763879d131239044bf8c171696261c68b8981119e2ac451d8a03000e202c555855d13ee378c0418daa93ef1574558812320da12347d9863d0c8642c44fb4ec784ae2a7a6d5c6830c7a190c32790b1154a) (ReplayFast.packedGroup 6 0x230c613859a800f27c41d788091c7e108419b802f00660e041bf8105044e49ac4e0845504fe001a4e0c8090ce340343e7443f9012004c00880151c7e256449b8421066e01bc33889c11a9610fc48a49c1866e0d5c1f18359164227344e088c3184e1684249922d24dd27062b8856f066e26dc4d7802507020dfc0f29097103a208441d88771152124c0d785a1122a2ffc1e282e7223119c60098011002a24dc210833700de22d421fcb4b0702043475a897a84af027c4f889c908420cdc4db89af002a004c008843f12b2441c1f382571c6234dc4ca898f1172374c60b8bff1bfe333c65483c1077e25ec1758b39194619c44f483ad13820e344de8db98bd63e224e0c357070206140d746718ce2448221fc06f0062005400980110066497c1b6836f12ea0e2470e409f9b72480421f8431086610d4911809e8b470db421e836e888b0e3c890443f8022004c00a843f12ee48046dc806f00da11144ba86710b4649d44ac879f130231c4718894313823f446d883d8938348040088013002a10fc4bb8db9088a25d433885a324ea25643cf898118e238c44a192670ad225fc640863d00de00c401786610c2a27547cf83d91b3a1164229924c8b4736e43f8459191960e0a222c8030fe110fe6dc87ff0fe248040088db9240a3e7c21f867113d2004c00a8e3f12b20e344de926b0ffe49844e08c87071200bc01984330496112413f443f9b72480490289d500223e7c3ff863d002a004c71f8959065e499c2b487f1083610cc21a809f0cca164421f8949021a39f46ce443f806200bc21f87d10b4605542228150887f00c4017843f087a053a902c7ff243d48066dc9200a3af15b48eb52018fde004c00880152402256440189750ce21e7c4c08c71240a1fe2881c64b220549a608885caa40b005400980110ffe25dc2188e3113914806037803100660db41b79275087a1fd26dcd20124d248144e28015002600449368975086a49e44ea927b0fe618f40378031002a004c00880330ce20db41d08db9129149ee93a89c4a4f3271421a866b24ea1fca93bc82311b20fc293ac06f006200cc1b6845306dd481600a801300224804934926d12ea10d401a8033071e48144bd866b0fe61ffc4bb9235a46a1e7a939c4c30bc948169009269240949c6333861aa40b49b438c9205002a004c0088975071e1e8c4bf8c81130e2e444db8025139a3c9c25686470b9a1a9c3568685172949b621a80150026004440187f30c7a19ac0e581c113aa49ac4a48d9d1256232c0868803002a004c008925f12b20cbc1c6838324da49be63f89c0a4db08c4902526b806200bc1d7814ea3af03848eb525f80de00c4019925ea4d315a4933c06f0f314886444897ea40348049104c9184620e4c648879ea4cb10c4931c3ff07ad38fe0378031006638fa338c06f07120e3c338526180de0e241c586718ce2271292fc3a306d949761fc83d6a4b70be41954c2f884a30ba5cbc39b172d49662b6859aa4af157492acf7f0ed549462818d90a41f06346c3406f806a00cc34c925100de483c3e389e197da2782929c7210c9a1f72928c06f00260054008920f21a225ba927c3c9054949360a789bc80df0054009801100de25da7a8c31d060d01be7a88015002600440378e6712e9492e31f8bf8a4930f9c719524798e61efa7a8c03500663d42922cbf912c1490e2138f350fbd48e64db89af004a1f6c1788f17247219f2920c2a10dc948fe1148fe0a47b1bb4701523b83ae1a0a91cc1ab16b548de3ce9235930248ce6389218a46318ec30d4a09805e00cc504522f839a071c1ed520b88360e02784cc4b1a3d2826194828880df004400980151e1225dc037920b141148b64db89af004a0d645908d66a4570ec43da52298462096a784c015002600447848960a44f1c6c7994f09802a004c0088f090da2008c3638947006601c4037920b22e21bb42ae92290ec6489c38d880313e148a600a806f241600cc03891710dda3b2a913c015006601c4037920b22e21bb43b187190e3627c43f7921f8fe219ac3348433013d482636a89c0a2d717ac764c3af0f6d283650683569b1f15ac0708d8f1b3901be0088013002a3b244bb806f22d5401e40487b29e8325846bec56b1b9501be7a0806f13e227540088013002a3b244bb921f1afa189c49b89cd0ae6482480389471a8e248c6288913127a268c2fe84d9002a004c0088bf90fba279438c896f0df21b8a803c6c7243e005400980110f661ae44038719200e008a904c011002a004c76489771e82131440492038d8e1eca7a0c9d50022004c00a8ec912ee1e5c7a089d1243e00540098011075e252490183a3068d480e00a801300220cf45bb8958a2d70054504c071006643048b8406f93aa004400980151d9225dc90f806f067a2564504916b13a22ddc1d789bca2d728243cb8f41a4063bd2504c9d500de35f40088013002a3b244bb8a09067a25643fd921f0f6a3d044a3916b0bda27344a484ad1d4a08c463e89c0a2d701b403886350cca199c306809f086e1fc41ff82ff07b53d060088013002a3b244bb87fb0f6a1ecc4ea8d7d141201bc7cf833d12b2487c1968031005e1b2c3678023139a25142ae920913a217c48b5814f127a3d02904c38b0ff6005400980110c4e17b449b89490ae604346ce892b11960e044b7841b145b1d043f8406f9afa)) (q (ReplayFast.packedGroup 6 0x31e60038c789a1b001c6864c37800e30da687c0071a1d26ce00389b2974f001c5d34bb9800e2ee25b4c00716d101e6003807896bf001c5af4b49800e2d225b1c00716c537f6242824f011a024431e8797097a291433786211d7e0f2c1ea927b14ca1f443f38dfca4f749ec3768da0a4f749ec90b8a5ca4f72ebc52c5235834206541ed5025a46a4092922c0f50be9483632987dca04b001c3cb8043008e49ec011902512ea1e744c48e41241a25ec2f2863d24894836812897524f6008c906879d1312390431389370c7e491293ec0070f2e49f2812d20d126618bc00388092049483690687d4a50302d45aa527f8a1a13d2927c2cb249d49f62f38fbaa4f7001c4998c78a4f3064c0bd526d9a3a1f82935c7190d85325615682da91bb001c93587ff1012025464a8943246a23747c2896f12e625d43728719249b34745a14f8585920a9277ac00724992376003926b0ffe20244ba8973192a250c20788dd0086011c1b487970f3a25fc60b8cff1f663e144bd4c9591ba49ac3ff8973101225d4207833d19ea0dac68e8007067a024c49992350faa067c64a841b199e1f8477a897a992b001c19e8c9507ae05f416489b291bb001c93587ff12e620244ba926d0046103c04a83890742111c3d3897f182e49ec4a1833d24f20f5c3ea86ff11b949e6003833d192a024c4999279032a05f41eb89b305920dba93dc007008a011c2108b43183a1c643618946a4f3001c049819f01fa189c49b817d0c8632547d98942a4eb103c0cd87d0a4df065c233526d901649ae20792350f9d499e0cd81e0a4c30e3c1978c429d830e7c76051cb8a4e472a92fc7410d85493638c871b140a251a91cc71b0aba3c4a91ac6ff12dd48b60f5823aa44b192433c46bd8e5e1af2911c5cd0a62172a90fc22f21ce1aa2085c10b0b9606b409852098dae1ee2897d12f1791481e3a29240a40b12b4900c5730c7e171a8dec6630bbd42660259098a317195c3f051858e621fc28a4c65919b9442e23284610f02203a860c5732181430e1138284a183194c2e55099894e134a806c6530fc13fc63308d3a9fa315cc31f85ca9b4f200c3d94d998ad617326b1c6850d0e2062504c61b13e3152437149e98e8e19943fc49e1835606b43f049d58ff21dc43f949cd8ffe3de24e4c6c50d2d271619d8571125126de2478b4e935f10141b7491d80e2212a05cc5e92291027e6548ffe80e3224c11d406f854210dc1ef406d82423e7c0e487f2806b082c88540338cb212a42e340319b4e351a017c63d0fdd009636787b6802b161c49b401381c224746a640118ada35343298d98800f001c0088013002a00944bb89c513d20ffc40489e0804b004c0088015000e27144f4809f13e201bc4bc8013002200540198f9b12b21eec01885ed12920e342f389d50c9204344e6832f006a00bc4a28025127a26544d1908101061f046678d7b07da48e2012c04b0c9204344db89af004a21a46e98b9d18a204cc5908383239244fc2e591c7017208a459e402f805e0054009801100660eb44e482850046089c5048bf8806b192490480150026004436389dd128d00c60368035006201c42dc91bd0b0218e24f2c1331ac60e0a4eec231138312b4752406f8026004400a8033000e27144f48f9b12b227044a480e1013e27c44ee897b00de27944b0406f813e27c403780150026004477ac6431d6a24da4f2c06f13ca24f448c8cd90b3527962c9801500662fe44f286d1176d27763248b769383004c00880150066001c4e289e91f36256404f89f1065e26bc0128123138217ac4e689d50ad619246e48dff199e109c4ee891512723fc42cd49dd806a00cc6408d47213227724e0c9c513d20ebc0098011002a00cc0038f9b12b20cbc018802f02aa05644e0810503a2203401187b71f121b1c4e68945128e15741c582310d0628261c18b4b1271272636b8a08938b001c0378031006627244e283f906dd38fe12286c29393005400980111c7e27244bb4e3fa18200d401986989a4f202c3e74ca588520e040db87e0993f02dc0b14c2587da462a590c42902120e024e8cda70b9927261c78035006648d24dec627137316042dd49838c861f84300841b02b60f6212bc80b1a4d001e04f89c904ae001c4dc89bd13e20054009801112ea25dc71f8959071e260c21089b7135e1e844bf8c171696333c61787df195246124c1c0130022005471f8959071e27c42108337006200bc4bc800b07562fc41c0810502aa17a43d0898313a926e64f88011002600544bb8975072a38fc2108337006a00cc5f8837f13721c24835869b128e1b4c91249b9802a004c0088975072a27c421080350066008c60e8253184a2772003c0110026005412b89771392027c4f888091c7e256400389b9071a2c844bd89d112f2179c2bf8ef493a30e343218421066e26dc4d780250ada352c6168915182e2d2c47188890fca0e042fe81e91e6a04240838ca493730044009801504ae25dc00385f9101201b403889bd138217b431a90c10f99001e0088013002a095c4bb8e3f12b22024003838b24dd001e0088013002a095c4bb8809013e26e449b8c9f13a238fc4ac89c9000e03844de83af0f66387636a82529643272421083370c92481a4e0c031005e00441d79011087f05640aa81dd0241001e40480130022005449b89f1087e26f4861856b000e) (q (ReplayFast.packedGroup 6 0x1cdc52e92f523c53b7e0fe82449bfb023c218834506862e1c3fc89331bfa497a6caca39011e3b7c9aa8a550d8e365425186bf26ba1694122937183fa1e622e1c5c31b394d7651c8edf26aa29543638d9509461afc047869725a707d41224d9594723b7c9aa8a5525a628e476f935514aa1b1c2f38a451b2a28d4025808f0122157426a8b9d12d61d8c38c8ff50d764d7426053558bce29345228d95146a012c256935514ba157467c802ea6ab29142f38a4d095a365451a80b1015e023c04680910da220343d9878b07120e8c38c8231021a43b4356832f209716444aa4edf9472412c6348a551dbe297436887b69dbf29146ca8a35009623f42ae802f173a41b426a848d1dbe4aac526402f8aba24f44b587630e321c6c5348bf9100600ba825ca391b2a28d4522808f011a02441c4904b0da21b1c3d58a5d14aa15741d190ed215624f44b587630e321c6c5fc802f14d142ae118832f0aba012c44c8dd3173a098412f838320da1354186820708de12ac9aa504ba096200c3d8504b811e0e8c51c904b14ba29a41298a4126e2114c22390ab0e321c6c52a8b870d7542ae522855d1b2a28d447e8763133a25ac5268b9d21564aaa9b8ca4517f6410c52a8a4d0e362672825c0b1015e023c0488d9f101a2fec3c6878b0dee1d626cac5ed1b2a29743688e27901a412a6cac091011e02346ca90ed0bda291405680ab0aba4dbc1d78a6902ae04143db86c714aa1c6c3b1896b1ba60cbc1c58e26a6df200c819536d875e4c729b5c5eb02414da61f387bf132a4d9e6568dbaa6cb0a8c3724c0b8b0e302a96fc0af015a01a403392df08d547a625891e8a6c71cc4402936188621fc29a9c40f26a54d7e2c5858912654d760108244a6b70cbc1c15359922617f29abc10902694d564fa80a1136a04240838b3c8e5b4adc39653538ffe1f422dec5bb0b7a15fc2fa535187fe1f529a7c3e11e114d3621d8460a00340044c74c4f989e0e0a7a9c32f1ea54d2e8198bd501f54d2600f80faa68f382c3ef53238c9215ac99185c6a687023c04680910c7a190c81093430c394d162828682a68713cc99b53418c861f7299fc5870c36187427993090f314cf62c7858d12654cee05780ab26730a240fa8286a66f02340339337003a0a8c0bd5337811e01a4499817905494cd624284c2a667162c3cc53318df21f32997c7230ed54cb63248b7b1b7e3f52995c6ed17114ca62b986531a8d4c9e3ab86e4a64b1f840da85caa647388c49153218ad633ea98fc4930b2d4c7605680ab00ce05640ab80c102014c6e59f86aaa6331a4c34c82770db14c5e2fe87bd09b21bb437153158b1a1e62989c7231dc9431e29a90c6993b320460b8c9c96ff163c5bf531184360dba987c9a31342246463892d50b2d4c362468d0699a7334c92c4ebf8c3a1e6419e8ebea617080c12f5309819e3afc983c3431265149e29385350ec54c168688a58a60713cc30d53018e462ce297fc2a50dd5122624484f50b1e24ca97ec1d50cf94bee229827ea5f31f3422087d4a5ef189c3d252f58aba2912979c17907b94bc60a58102a5df31c47a452ed849609fa975c79d14c100c62b980310f394ba607585f4a5cf02c405792e594b21cc44028788a5c715b467d52e182f218826a7c0af015a353a96fc469086210627fec5731ffa40325c3cf71048903360668b86a2af0ccc8ab52dd884e1c8c3f152db982e326a96cc58322114b5e11386be9d033a0453252d5891a3b8a969ca5d25a3337c52c52cf82ae056406081209cb7320460b89f5016202bc05089b5095a351c2e78e950f1e15dc2ba87190e361c943f086ab14ba29640da86f7210e396c3c352cd81ee16da965c23f05054b263c883589e5b02bc0568f2ca58f1c0424d86e30a8e122a2e1c7930b854b160cf8d192587007c07e52c185461ba295cc36d06d2067495c52bf867a0da495ec401080601e295dc33f06da0da434a8697033a146c95cc2d900f14ade4128964a56b10dc959c7490ff14676171919ca5631b3c6105215978a320474a85c70b9e1c943c785750aee485274acbc519023a52488c911134d4abe182843b01361d52955c57f25554ab62c7866302ea1872955c5e70b69423e28e81a100f115e62bc908ea5530cf48fd52a7831e05f2952c4070f9d4a8e3e887cd08123352950cb49082e1f4294fc6cd253b090435d529ba10219e433e855103162d6a94cc66b252f10d43f952958ffe3bde3a68ef6a527072c08d529190160ca43c6528f867e0d0493e528d86820cfc502833d1f7a120424286c31d060912945c4e90dd14a264e28339103134162108b4306fe1c6468252118b02484469d5287946a006400d801712914a162ad9224a5072bac87f8ab6a4f70db40638f0a98f711bc63d4bc38e821ae2003c007178547ce00391f2a387001c8e14c3d800e30f28ffc00723fd2d760038b5ca053001c81451dd800e477265cc0071971323e0038c8e9aa7001c6a94897800e225a681c0071a0542be00390ae9f97001c7e54d2b800e34aa7e1c0071f853cc60038f30812b001c04a4fa7800e3e9a7e0c0071f8127b600389ec8127001c0494043800e010a04bc007012d011600380449f77001c7dd4047800e011a502c007140922de00388b69f27001c7c94f0d800e3c32671c00719c520f6003883c9e17001c7854d39800e34e266ac00719a9) (ReplayFast.packedGroup 6 0x8c4048808f011a43b41978d9b1c7b1bb40178e809b370244047808d21da29240348b690d3200741018c831c7a28d2641c04b1906376a453ca55147215744fa80a1136a08c46cd8a350722012c4538a65005e1bbc37886ed17f21a0c34c81ad03ae080c5ac825f113a2fcc26a84ab16721c7c8284d9b87524744534871b0fbe2d0c6cd4d1b8b7e2d946788a61255629243638a550daa28e405680ab1232373c68d838904620e4451a91d10bd629a40ac871b01aa1aa43c7859a9a3733c453086d50d8e16fc5b292ab1a36374c44c86c714aa1b5451c82311e5a28d4025825f0406229c34c8a650dda00ba796c6d514721b1c52a8231015a02ac1d485eb02ae04141c18385066e366e20d8f2d1481346e6e98a55147202b4055808f011a019c04890ed07160cbc11890ab070628d408285eb02a2366c08085e1003e130a678cd1b19e135060178a6499e335043768cf114ca296437886ef0aba33c4532875b015e02b404780690d323a34534921d0dca07dc152843126be1e641e4833d08c209dc4c6521d8d32080c3cd80af015a023c04680910e821b6498c822121da4b7c3f48461221b0f849304e8d8b7e2d94047808d0122359c31e8643267e40826b3c9a324a624f44fa80a1136a3c5c34087dd16b227849804cf18eb616fc5b2808f01221eec4788a5921a233c420783ff0eae290436489f69aaf007c0bd4d4192d615742df8b65005e1d8c532871914b233c604780690dfe1b94868869903ee0ffc15242e58d261a6413b85ef2639093e3ff83ff1a9d00be7468cf1005e358452e402f948a3504526855d005e24f44b58bf9244a1d8c31e921d14d100be2ae8cf11aae28e46a08a4d0746093c524856b005e27d405089b5123231442cd931f01aa0dac1f087c5132e26647478e411ae61d8c5fc8683061e0b94863864b03122d6a6b0c6d117cd35061278a491cce298467883a3005e1ef44ca89190f3215a49af859b04363582678ccf10f7a26647208995123235041c48091011e0234876824f14921eec1c6838b146a28e498e85eb259629145268a691b22192478193229a830244047808d21da0e3c5304cf1966e33c47018a610122023c04690ed005e093c5248c511a8229346a68d871b2228d406a848d1ace1e642c78e3c9ca7080c34b4d67949a02b4055808f011a02448108fd1020a053c0a883b10f5e41e473d87989a830244047808d21da00bc1278a491a8233646a54d419c0629841278a350bd64db2506d31f091e4432017c02f1d19245e1f38a0c805f0cb41278a49011e0234048802f003a007c062834501960d0452090ed07ce1f0c4ca88b9122e28d4677c0e1071a0d5a48bc0ad015601a40a7815107621ebc1128bb6805f1ef44cb89991d1e390401786d10d8e29745228a5517f2157431e89170ec500be017833d14821ef44c78c171ca6023c19f824517ce29741d187b3100629a45a187190e361aec52a402f9ca628e41278a49011e023404890ed1b824bd451a80e1260e4cec34b848d19de394c6e08a3925ea28d41278a490122023c04690ed260e4cec34b832d072e03844fa89b51a824bac70c83e707da081c5208343126609142368d67122a246c48f8b4b190a21bc23f8a450d7e012c52a81330462041c017837f04c2208417188b306254cee36886c714ba29140178a549acf03844fa80a1136a352c6b385a0a60f0e5c070832d13ea02844da89191172352c2d092eb1c32359e6b3849314894bd61278e3d875e019c08080ad0156023471e4e53849e292405780ab011e023404886d51aae43b41d6828904061ef44ca88b925d6394c51a52eb865a4b461c68ddaa597355c40183ad25bd394e0338d57020202b4055808d076238f698e936b029d365624e85ba849f399c5308d95049e38f404786d5015e02ac3cc8e5304960eb41434e53815e02ac10a81fd050538f636a85830b0a24cc1d6933a9c271b549bb4d578daa02bc0558d569c23193466e4dbb81ee35b61d2836c976303dc2fa48518f7a384c4ca424f9b2a023c04680911762438c6b6801f093a160c74190ed1c222984428824f0f320d1c6dd8e3d0fdd21465308091011e023474190ed0d921a5c10185bb01aa2142708c8fd25564de26b6cbb11b2a1b240488d6d0982394c35c4dbb871e4bd26b6cd951762438c4998dbb0d9216fc5b28d6d14c2384496592f50d7135b66b68ef0a597365425185bf16ca438c4998dbb148a38443d089871a2e4b4452e855d099e12346b685baa1c71b2405780ab042a4b2a6ddc6c9012216142bf8933165b13045964bb19b2a02446dd85830b0a15fc733893309822ec45304e13995a39526ddca690f320244047808d1b2a4e0c87690e30d921ef44ca92eb195a384c6dd8a60a5d7007c3648995131e32b460b87dd0e321ae425e937925d5438e98490e314820d1498350e3811e0234048937f0842263c8838c172042333c3f08b6521c54e0e5b39381893a3a0a6abc2211aad4dfe1f387bea6fb08849bdc39f06d121461c78850a6f3024447e93790b76127449984c117614de603393790bda16c474180faa6f31b240338c6918420ec407d53778bda4dd61d887b6a6e70d143cc4e1391fa18f43248a4d1de2179c3db8e1317754d7615f82bb04b54d56034834506860cf44998225093a1a6434b86f70db136566ca8a6114720e4c70152f58e32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd1a055c08f00d20a949278d4e814300bc4018c7f11fa0b94033806b0942028405587971b821e9434588f125be1ebc2db80c526951e9671e869481570b9403584a1005e200c05587b10eb316943cc40ab805e0244047808d05ca01ac25080a121da0cbc4018c7f14724dbc51a8391091a1b443638a5d14aa1574118906d11ea2d2c1c189671cd5028640183a317aa2d9c3d985b11d6100be172848d012229843ac8a3d014202ac532802f0dda1e9424e8b67120229742ae8a590f3a261c68b84cf12ce29342568a550e8226d63cc85811315259e2bf8798920302ac532802f0dda4b9c05047a594c202ac05082e5091a023c0468067012201ac52484a10c76120c2408cfb0ad615b452690210cc2186a055c0a112022982050ce3d14d21d6451e896714ba02842078d268143299452c8a6114d21e744c38b9112fe259c52e8cdf14aa2ff451c80a10f4a2d92050ca6112ce297466f8a550f3a2624720897f182e2604638802f13ea02844da80ab14821f743938bc38f8219f416189e12535290635b802f0a0a27d4050808f011a024431e86490c9e190c52690210f82161c30d82c326861bcc37289570e323b9449040ab94c21e744c48e4112fe305c4c38d17195a1d6451e82e5091a02b4055808f011a024403584cf20da12ac2568a35149a0e844fb90210b0e290431e861b0902383c2504a4193ea02843ee86811e2e1c9c4f08e5e93ef190c33c496794c21d6451e855d0f3a26246568e4112ce27dc532802f0dde1bc452c8d670c923a3452649f7881e4c124b3d22516c91d665308349178629944808e3d0eb229744b3879c8eb3299405880af011e024440587890f1a1b4c36289f70eb229041ff8bec92cf29944808a691c7a0b94047806900d629644b387190e361b945988a5509424bdc3ea83ff14820a9487189f692cf25fc60b8a65120229a471e89671ae3192479b496794ca29a45b287d507fe259a480c2e5091a24046b88e3d11e135c65b292f70f4229244c08cfd984e36425e1ca61016202bc01786ed19fa2f0c9728a5c978700bc37682e5091a0244035855d14b21e744c38d17099e128c5e187190dca1b8c59884a109ea160499b8d7114aa12b45268b651fe135c604780690f321b0c35c81ff249e43943648dfc9787378c0178a590de21bbc2ae879d1302261c4bf8c71102e3a3c68b8b9116961dac7a48bc29a830e3c1ab4bc38aba0b9424684cf0a62135c4fa80a1136a210c41d8b59112222cc41a8bc31242473418881b7073209541c24bc389460c341708a39009a0e6c6a08a550d922f0a6a0c9f5136a129c35487910d0e08345aa8d1b81ae0d6267eca61005e27d405089b514d21e744c0898712fe32b46388e8f182e3d2467e8a5d0aba1bbc37892531ace20ec3278921233a4cba67eca6114d21e744bf8c1706922ff40058a4119fa346c6bb4cfd86922984534800b148228e41cc802f0dda0b9405880af00d61e1c3628a5519fa293452c86e516620a8c250935f26aa1e6268dc02f0dda0b94047808d01221c643b88d7b0fbe1f747438a4d16ca106c31e90210b0e186c30e8ee109024d0c98483d707c21a5466cc20324c12ff6534879d12fe305c01786ed05ca02c4057808f011a024436987870e3235ec3ee8e87149a2d9431e90210b0e186c30e84810d2a0854499817912cf2d0c52048a797fa17c2244c091004207d426086be85cb0b9471e869285cb229c52682e514c223f436886c714ba295425684891c7a1a6410d896719b2171c2b4856b149216ec1b2879899b323f48328967811e0234048863d0c7e408499e8ebe89130b9453088a7149a346c36a8a390d8e2954256868d131a12245e28a590dca1c6476d44898d8e295425686d114ba1b5451c8091011e02346e08cd90d1a01a4112801d131a157405680ab00ce23d426a804b146a12244a9890f0b8e173431f810520421e642c08101029e1ebc0a84489895a157447a84d512ce2964372871922a61daa172c8a7149a0b9436486c514ba346c3468a5909123d6c5344489811e01a4048806b0e821b94371898d03ee0a9419e84890f310b961728d1b94b21a644afc6ed0dfe3502172c95f0f361b641108e2f05c91e963248e5a85cb229c5268a55095a257c52e855d0f361b64110879d130e345c26a8a5904ee1a341018cfd14d20244047808d21da1e744c48e411302205c3cd80af015a498419783e106b20b945328bc9148210c423042e5a1a21e94313868305ca04b451a495f914e293452a84ad0eb61b4c74b8a39072633f434c82030f4e08c44fa89b5130e25fc6428b911696320435586ad0f1e1e4434390c721ce1cac8fe895e99fb19243d3898712fe2e4472d4cf18b9e2fac66748a7914e297436886d314c228e41c988a714ba1b4453086c514aa1b4c51c8cf1147a33f41188e970d32086c9af8d1b020a1e8c4bf8b4b1d51346e74b869904364d7c05680ab0f320d941af814e99fb3a5c34c820314c228d40258cfc99e3229c52e86d114c21b1452a87a312fe2d2c3698a3904620cbc1c1837f036a106c60b898118e216fc5b28cf11a3620147124d1b94c22994017841b069227d405680a1136a29a42138f490f820f84161910b10b6048c1d94cf19d2e23c44058d7114d1229e2df8b65011e02340488cf114c21b5436392ab1472346c49e896b1346229c876838b14aa) (ReplayFast.packedGroup 6 0x2747e384c10d854aa63a687f09f934aa420a84171f914aa63cb836f26da16a461e87d4a4cb4aa44bf8c1726ee15fc2c2858312f61e5c932843126d54db63cb80f906dd49961f0857f24ca4db4954898118e216142c18581270610243e08af2a70725ec671938ca6db15fc2c2858312f616043cb807500ee3f2c10181f704364e3c8868aa2a4cb15fc954898118e216142c1897b0b021e5c9c1926515e64db437687bf07c24e449ca870115d94e5638b82a3272710c41eb539180e60a5c9c7c3d707ba10e40be536d8f2e16042c2857f0b0625ec9c1936d0d32127c9c6caed05461b94960874709e94e2e1fe83fb00f14dae9b583d6a6db080c0fb821b154610c488683d6a4cb4e0c3cb936d24c94e263ea938788124e1620380789f9301e461e8fc8a7074aa44bf8c1726ed4de685887e0a6ef15fc57a858115d216142c1897b0f2e3f8c62a87dd08361c647988aeca6db15fc2c2858312f64dae1518aeca5531e842bf838f15460e241ca8a7507f24aa29afc4ad1b6934fe3ef8ca91a7d4d5614b83d6a69b0f4c8fa534b8e661cd400b508f8dc61ba417f8733226d00be017908ea57300bc95c52bf805e4afa951c02f25454aee01792ba800f00bc00351f3805e47ca61ec02f187947fe01791fe96bb00bc5ae5029805e40a28eec02f23b932e60178cb8991f00bc6474d53805e354a44bc02f112d340e0178d029f9700bc7e54d2b805e34aa7e1c02f1f853cc60178f309f8300bc7e04019805e006200bc02f002d006e017801a9fbb00bc7ee4f93805e3e4a786c02f1e19338e0178ce2907b00bc41e4ed7805e3b5a69cc02f1a7133560178cd498f300bc63c4d0d805e3432694c02f1a5130de0178c369a1f00bc68749b3805e26ca5dec02f17792ed60178bb4974f00bc5d34bb9805e2ee2029c02f00a52eb60178bac80f300bc03c4b5f805e2d7a5a4c02f16912d8e0178b62a6870b0c93b533f8ad62cca99ec56f0ae22cfa99dc02f11fa005c00d8019008e1b0299bc02f0c52189403c533581ee06640cd91fb0f2e16da997c19302f944c6017801b22613bbe01786650cce3bba98ec63d0fe54c260178f0d0e2d4c1e017822123c21a5c28d92b89f73176c7dc5305978a2d2c6b4879107054af601792bca6030b6416b8370923b2d0c38d919f1f6614d421083371fc2329448e52f7805e2d243725137805e006c89b52f58c7a2fe2975c54325cf161c3118c0b0c364b960ca8e2ea5bf030408d426f839a09ba965c4ab0aa21352963c6bf0d724a861818244a53f189431052898dd21b8c17f82a4a49f04740e7521d805e006400b801b1285482601787311f8147d617e82a4a3af00bc95087cca39f00bc4048896a39b0eb47c44f7d972226947be51cb8f1e470e3248e7ea2bf0eb44069208a2a714fc24284f4a1cf008427782a6a1cb1b3c35d50e3842a3f1a86cc34506862562857c74d0ff138be0e18e2ea1571b1435d508782e20f72828c5550ec5327e30285fd0366327a822c73d0fdd407621a843321d9402e0e480d29fe31bb47dfd1870cf13e1629b90449e6f108419b83869e5b094c54e4edb925226843f24ebf85aa0f5a758cc1711c61f843ee85fd05e214bc69f4ea98e922aa274bc4f309813a3619b8a9c9d13143c27b4e818c7e19e2735c56b1cbf3cbc3de4e5b8c46186c0ca817a9c7b01cc31d4e2f819205ea6a7c02f0fe6353c3f74e25805e005c8e14e0f973a133a6fec1950a3218ea3cac56b1b6a1e5425884af119639ba6e0c6691b431d1c3f74d9b8e921fc26c7c3050ea535de3a48b109acf00bc00c801b002e25da6a7c1c91759349e18188fd805e23f2682c7491605337e19b8d0499831e3c8054b67849a2d9a005c349001529861978a608ea31b1c86c474f805e064403c46378e9e02743a846338c6601d431b4bfda056457a5bac79125112d9e3ec825296cb00fc8fa4b2b8692094a005c7d9001529a601e908689c313849634a658662475a530c38d1b1d29760528e5e94b3276c80e4a558e162dd2526c5491f7d292639d929e948b02a48e54a41807e473251ec2fb21c928e629f9334946b07fc92749f583ee3e124dac0c9239d257e0178019002e006c4a34933805e005c00d8019140924060178cc091fb006485747a595ca2c7c62d8af285cb089434c40b190de247a057c3ff0fa100be0178a4481570cdc1c140a188423f82048c01d04363c2a047c0d50b4102364968b3880d7120c2bf84a080d3192425684cf1d2a23d2033c3430f3100be71e802f016202bc03386d11655019e52c80ab0142023c034809100ce1d5c03586e503fe24cc1a282a480d70b9405080ab00d61284048808f00ce1d5c04644898c861f744d38e4113ed023604889b480cf0b9403580ab0942028401786c70d2a019c2c2879911fa0234127c8090f99019e36388fd00ce24cc10d84890bce3bc43db83af01f502b66619224811b02bc056808f011a01a40338b6703f2089449983ad068a10649a640ab814200bc17280af015a023c03480910042120471e80ab049e203452c8b310dd21d5c152924f0d8e0cf41e78695044a0eb4230424f85ca120c3cc40ab8042028401782e5011e01a404880ab14b22cc43ab86c70f661a541d18c87044902ae05880af1d11028601782e50142007c010848309021e6440188fd00d201ac0558da11d2e257c38b9353049e)) (q (ReplayFast.packedGroup 6 0x2b02a39c7e10fbe50d438d943aa8e32b0455a8b9714dd51be18282fd0dc951b654d8b1d15620e6454d8b0b103e2c72a35c02109421a3c03a850d28cf519ca34c1cd038a187aa33c01d003224040bd82fd0c421e5c100546580162af2a1bc19102f5507604d941d013a50dc21d54638daa515aa2fc253158550dea1b8581283a026c00e8665168e186c908854302b605ec0c881930faa517aa30c331197d517e2c085b728be1ea43f7545f88361e64196833f284b2c44a128981119e2aa465f8abca8bb2c545828ad115de34462568d10a6e34dc43615437804250dc27184a0a8b705540ab81970201508619f942128a22b7c2b58af1088a2a8aa2ccae10ad62bbaa10d42115bd50dea0e809d013650dc21d545784a62af2a2ac56b15d950fea1f8af4a8a730dc3ea5451956e15ac55a5437a83a026c010801d286605ec03a84a0a867199430f541d813a0d0ca19941d24220f4c34786d30d8a50daa27c44708861e22a1cc3a123f55076a1986d128661234a0e94390c7a0d0c20d87990ad2512ca26c7e113462464656879d0b2e2b8aa25cb1d19f62b9aa1cd4330042128428686c50da61a3c1a1809d2872187aa18c79d160d5076332873d28625072a24c36f23aa03f2a19c343000a50caa23c3a7220d510658f864915e550ee3248aeaa86b2c643248aeea86750d4218809d00421a3c36386d5094250cc286865f258250ec2b49440a88b12b457654418c7a2bb4363841b161a50fc3f089a3134e314472085c72882510e2568acea8832fe482d543f95ae2b9c6be8b0aa87b2c142568ad0a8770d0c310943987a650de1248200a3db47b457a543586860014218841b091a50cc32f854125822bb4587879d130225fc6138c17199e47b2a19d4310d1e10c41a180210942507428692c10c3e18dc1e986b3040150c61a18eb4a85f1924576542d8c922bc2a15c32305b550a631e841b16261f84a13c9a3195a50963ce8b0ea8473644576542199f62c3aa0fc32f103d507634783430042128428685130c3e152c1e984c50d6a0802a0dc8c313021e7453f8f5315e150662048078a82f144c25051d9867a02027c0d1d91112109c7c05415967e0dfaa09c07909d63f02a08c33d0dca1bec41e940fa57a421aa06c1c301920482a05c6291de1502603a80770831501e40a9402a80b05647c48054a60716349815403883a107c59c540184420e7c1b853c980324f224d7c33d135d170e49188c30b854ffe2c092111dc218829fed3ab06dd4fee6c885970ada2ba29d0c079273e4e829fcc799067e0d0402353f7847e4f3a9fac6b90d861b2412241198b1604642f253f38d924fc610a8bb6a7df0d0419f93d4a61b3a3c68b8763261a133a9f6c5dd0bbe12fc08b8e24a7d7085c2f492cca7d3062452e53e781ee02e29f2c6c90d7540de0ae90368deb01944ae86f4a7c726044c38c711d1e3d2461290baa7c32a649efca811f5e2c5a9eec3e726fe46b41e048f191e21f442098c3ca7b7078423453d98b72286407d53d7803612e47ee53d5897a011a9e9c01b12dd4f4669386be9ca7123472953cf8d921afa9e6c4bd0d854f2e26c85fca793005c00d8972a78f1d143a18e24a78b223c41f53c38e6e20143fa53c189e64a229dfc4bd097e005c02353bd8036005c00c897aa777067c07e53b98e8e1fe2658c39d00961e9c6588132a76f0e740258352a76b0b3c19553b38a7213029d8c21b06d93f767ee85890bc94ebe02a85ef02a94eb6662867ea7570d0419f8972a75315ac6da53a78a3a20249d3846708c6066c1d78079059a3d0c1ed53a78a3a0b4c03c8195246a0f64179834306561be415353a5875a118c2328323033601e29d1c4350fe127462b589d10f394e86079836a8f031e043bd82daa73f10342058078a73b15b46d4539b9de24aac0ce851b00f14e5e9cb861ca733160469d93978c3605c427580789cdf374c45586851cdd4e563759391932628f29c7c58d0b1e251a9c6c5e71d0926462038990a7071f3c3e6862f23e5411e2109046a6db2024814510784260da2387c7d10f9a1c3c8f950478afe1604574821715e216142c1897b0f2e190c3f089a118e2411c579910715460e8c6d8821b06d1411e2bf8217208e2bc2827c6bb209e1afa823c809208d49963768d748caf26044bf8c71182e467c32b92650e4219543ee5265884a2d9e8c68b668caf25fc60b919f130231c48c687e11952195c5b3c9212331085e10b8995195a2d9c3cf4f1f8e7a00625b3c3890afe16142c1897b0f2e0e3c1ca8393154629d454680f71649085e2bf821715e6499455b85850b0625ec3cb87c10f7a38c41f086ed1546086c34c85ab06dd24763a48aec8b530a7c00c42178afe1e5c10b891d081e16a248ec57f15460e3c2bf9265156e31e42c2858312f6247457a87ff208d247657781e31496284c3cf8b6712fe305c5a5891c8b534db41b785a90faa2d245764b938cde1fe210bc2170afe499455b85850b0625ec5c98f0d08220b5c10887cf0ffe094a5c9c57f042e2a8c101858115d2499455b856927063c7c3e887ff1fc62bd43cf898112fe205c4898c17172631541dc86009e3f2a8c1018f1ea70715fc10b9377871e2a8a10bc57f0b0a160c4bd85810f2e085c1098f0d151a4d4c2078af51fc64ddc1c4839d23f629d29bbc57f24ca420c55b4f1f87c23c7a9b5c1fb0552) (q (ReplayFast.packedGroup 6 0x1464a7e95092a2e1b62a84c5a30d1e1cc437186e509e20b2c289944f06e153f636487411d664fe471f47b58b1a1ed2a6ecc3b12f151fe1c9881ea8531e64759834101251ed600f84f329b9168e3478edd0a32168c3da849d28fe53f4a144d0d90123432a7ec1cd29fa1b5431d819f0342515ca83c3a306e153be23e9193963a2b4c8c98b1488fb1e744bf8c170fc211f2a14c5a3285251fe3da947f0b451ed62d181cd1dba1824a8a85b30b5a1ed4a8386c729de073432f87990986178469883af20221134a0255078f6a50a42d147b59dba545499b86270b5a16cc2d181cd0d1e146433087eb0fda1994a4d89010a261b0ca8387b5086610f422180191929541e3f687eb0a12547aa7ec9b30876343461b844b05fa0b6aa7bc33f06823eeaa6dc09529b5168e76e85a3003e1634a7b54f5a97e2c4ca8894b700164c8455054e5923232b4a7254f39c622aa2a12c995131e32b460b879d0fbe2c727cbc19f03420dba2d1c68f1dba54542d994f31f2e168ca8394628b4716b431485810836168c58794ed098653f4a1254ed813653b22d1c5b30d1e146436492af28ae52d42d1833f14093e5ea798edd2a2a16cc2c0868f0a321b4ca2b94b50b463e5c19f9508a9e73b74a8a86290b0253c4a7a94f30f323af43118ee10a863b0aa79d4f31dba189c2d985192a3f1b64a8b8b0f2a3b1e744c08c711622546e5548e311579546655b810d14dd545e9cf9400a9e7160476e93370d1e1e6421994f31996112c22082db03fe0ab2a85c3050fdd53d676e951529ea144c29e877f0fdd136ea8584daa9eb4cdc2c0843329ea53caa8acd191db9544ea5f82532a232ad4a288cfaaa0f168ca83833f12dd543e55a8ae700162a82a86c7ff1a1930ee61d8d90aa171f0487f8994aa13528431155078682168aa10d421040154162a4801aaa072bcc67f8b1e96c30a645b08018aa0331c4a0d8aac89b72b0c5848b1b09b62a6287fcdd3195a1e7c5608a9721fe2c1aa7fd39f06e153f6a7e85e31dc20724a7654fd8bc638bc31154fb803653e600c947ca9ef1204a6e54f5900a1cf428454f3a9e23b8400b94dca9e3026c0e28ee10c4553be33a94ed813a10eaa75c809202153963ce94e195c6364457854dd9f2e188aa3fc1cd0cca10cc00d52f9930231c43de8b109f2f06540e2817a9dbb106c76e92f91f2e51bca6e849d0b0251fca7594e1299e025ca7186d10d8e1d5ca7254eb8b0253843f694e58dca0f3c3cc54e18b02524c69d54dda9ba073497c946f29ca3b7420d94c30dc6152400d94e129c5537697c8f9729865372a74c71b1a25539e95e836ea9cb10c47cb54dd8c3e0f4c3744f97a9ba51fc97c946f1f2e10eaa71c01729a53e5ea6e947f25f251bc76e848d093a3e5c526801712c2011c480863d0fd61fb4330925f0dca25ec289895f054a12b416387890046157426794df9a2e24fc5fc4f978b0251bc69d8f9702b605ec4a1818100e6064c8fa87d50dca25dca6f843aa9c31b446f554df8e323e5c4b08043008a011c01b892f11c2186c278841b1816497c398897b12be008c3cc84ad065a157426788f711ea2e744678bc51d2a25ac1e283c10d5a191c325876305ce0ad449086ef1075537697c946f1dba53740e68a4d00365252a6dc0172262006c4bc866129b5537697c8edd260652527cbc58f1f2e005aa6dd32112f55256a6184a100ee4a2297ccedd25f25254a6cc49d27fe535e0bc896ea9a725cc31e94d2a92b3b7497c94c325c225bc2c69494a9ab25d49368972a9a71f8468e8974a9a32dfca50861aa99f005c2a092e0a8d325bc970c58f25c14be697c9468a9972c74a4f879ea98f2c0c38d8b0ca96b4e7c6f9c3411be552165678a9316062bb4a5a8a7aa8d352143478edd29961b54a6394570c7a51a421d809d1dc2519c20d83a329920f8458987e1134231c43e08b10a7bb0cc49ee54cd8bca17742f589b4a9973b74a429429298d53261b894370c41531ea34843b28ce528aa62c7551265530e28684810941530658f8b0916362c5c5578a8107363072a5fcac1163a002c55654859dba10cca589484a5074a0c54654bda73e0dbaa42d46929461994a4254bb95822ab419883c0a9730b6c03c54b7956e002c55154b5895a43a2a59c02713754f869f08ad4a9631634a57c58f12dd52b6a288ab71b3a29baa55c5690b1a163ca54c97919f625d2a34c09b1dc251a2a53d465155152961298ac49037206c4e354a38f32187430d80cf29433b842408096a84f509c3ef549f871e2ac2a4ed43727fd526e23f84c08a27144c2b154998d9e38faa4bc01700455256310949387a21e62a48cdd31ab139267248b1ca91f2c4c3f0948d934632b4a45c79f161d5226332861b290f16342c78096a75312b49d45485803651f600b896ea8d749e43ea5437818650daa33c58d0b1e0252a12cb13283b3474a394edd9dba5074a35947f085a00627f4c7e11fd22c3a76ed41d28d651fc00c82f705fa0c1434786e528fa3b849ff946702b6064c0c787d5284a1ea476e5483960a2a545688a7d13ba2bbaa12c90100320bf41008305067e0cb43729424a9031754260542588365092a3fc1cd038a34eaa3ec581003a16dca1b93fea8d75074010946b0d1e51ec00c8177039a187c77084eb094151ee1a1830128f30a741005477886e10e400c546ba83a51aaa3ac2531fce) (ReplayFast.packedGroup 6 0x312c688cb1b16122bcc6888ad498973c24569855d09ae312c47b55bf98262acaadec5fb13853b06022809500820d1c15283231d8156ee2c08b471a761fe47b39437019e1d2436c80192a2e0d1aadcca2d0fe61fc431e86610e321d2400b8eef00324ef44af89610f3a55e62568e9512fd524ea49827da84216041e393ff286e16dcadc827c9183064c460427da86e1e64abc8ebd019e198433280730326063c2fa949b281a56ec36c83ab029e09f423055bb8d92567c92d87e708cd56e6a10858127fe0f1c3cc8ebd0326063c40284670eea1fc2adbc4ad1ad150861e3848d284215a42c795b713d256e43a4956728cd56e6898801919f625e2adbc5872b6b1234aa055b395ba2b646a38ac6ab631e5c7e39466a4df067493755af80e605bc04a82a4a84350845a395a2ab5b038469055ab83be0542ad1d4c3292a564400c5421ab461a3c1e3848d0f3255e43328ee10c42033ca6d81fd03fe5082a6dc66529b556a6231846707563d0aa10d4211621569e77095710cca1fd2ad2cebd0f31568e33094c30c355686a388a9ca44348843ce559f92663f14502559d89d6514aacdc10f16c956660608042ab2f103ca2b5595873e0db2a26d42d08425132ac9c17b0b52152430f5561ab2213acab386e5052a5582ac8c6e305fe1ba2ac7c099054a1b92ac6d58b0e363ecc55f558b9f662aea7efc7491fbd35066a08aaaab13305c67f558781321d5caad558581321d5aac1cabf1c622aaaac0c749052a1b92abfc17501254bee19181ff042207f497d82daaa3f0064a8f557d9ece3dec51686670fce497c37282fb126555ee3a682410d8555e63fc95710c3555dea8287deaaeb08741b45573863a118aab8c5431dc1523ea479505162555be9cf82950592005c9e4895f243a52f41b88975128a0cb41c49568aadb0f9c1e1556b8bc203047dd46898b6e557c27895672ac20a5400b93c912be48744a2897504a64b347e98688aad3108440f55678b521b92ab2c34101a5558e14c86e8aab705ac0ba955b00f1558603c82a501de0252aafc61b2aaa1882aaec3c713a9524e39883c72925556e85c8092aab350dc1b7555795e62c246a38ad49d1b0cbc7465555838e50da6f7c3891bdd554e31e954f162555461c98a92aa9f2c3c3ce897f182e3edaaa5c421158554162108abca9e32b0c58d8af315020cdc210879d1fa62d345bd5493900a1fc29b3c3210f113b7600b817a8b473d0c23343c7891a3b7428c85a3078e4d9c2c684812a0a53c424e94932a9601cc7ce863aaa9b531c3ef89a51d1e1dac586554b8b1a106c03c81710c462c4c31e87e11346246421695498036197ca11d42315bd551e31e8622aa7b0e8c1b554938b1a54fca495367878e168c76e85190da24d9c34786c722e24cdc218952ca6cf3b7428c85a30d1e45c42c093670f3153be00c896ea6cf0d147f4c34312dd11f62c0938d2a7a17821e3c5a31dba146420d83c70b1a120423f950529e21a3c23e89b3080e19c49b3801b1fd2159caa3844b05b60f4c311863d29dd551ea9f87e90a953fa6687847d878e127434785a30b1a5414a7884811dba146423e8fe8a6cf0bf417b82da9fd3163420d863b02e2067c31194e70c7a54fc5898aa923261f849b389a288fb1b1476e85190b460f1c240847f0b1a5414a78849d08fa1b4c347841b0c7605c40cf862329ce18f47f4946c88fb163421b847d003614ecaa2c6232a87065431d550589021634374946f16620f4c31181cd2a09550656f8aed26422c3aa9fc4370cca006aa49d4930c4554e6567906d14f5545614d86e8a8372b9c61d8af496c3152c00d447d886e10e400d86650e7a152a1e3c5a31dba54542c0933708fa1a3c19183c688fb3b74a8a941b266e1604a0e85a3083654e4216842f0db254eca9f8f7b16c2005c9de93c912ea192423e553f96262c3ca17847caa7b197c71254f1839a53c2a9dc799068a0d0c7dd55399dba545499b85b30b46146420d868f0d8a539c1fd832705b60a6c58795379fca2aa4a9acb03283e2a4aa36cab1065e51b2a99c9b50bc53dd633287471ee954c639886e49eab19847aa54e7867a539aa97c29712dd54b6a37829b0dca1ba42788756aa531ba41e98622878f0f1c3cc54fd9366101c338541b8862168a78ed32112f10f1e1e783c705b5168e76e85190d1e168ca3794fd2a525074a0d86c70daa45c402a85810b6610ec0e481bf1e3a50a40a889c184a62a1c5628a9d15662aec55b8a6f046219244e0552980421ed452681cd0035506e76e941b0b023462a0dd4fd0b4651bca0d81cd087552dea5b8af4aa4f182c37185490ead50762d68d18a83753f42d1946f1dba106c2468d190b6616b4313933729da10ec0e481bf2852549c36486d30646130c3ab880f0bc61b94a0e82cb08d60eaca0d8c712a52268c656879d2a57548458d5529aa0651cc56255039c62540aa93c05504a651d40a88a87158a2acc4c3897f14de345c60b804b09a6333c25185e1156d5076558941d1559548e020827ea9fb168ca37868f1dba1464a9187b529fa45c42c086290b5a4cdc3cc9525086a2d84a8f552590062f52a91c60b0fda1b8aa90cac11c622ab2a7ecedd0b461ed4a3795150b0218a499b94fd086a2d843cc951f868e3af46238016aa133dec36487990e82526c76f86c2a9fb3b742d187b52a2a4cdc2d9858128de)))) (q (q (ReplayFast.packedGroup 6 0x26c77090cb0d8a1b4ca4982a8a92b50ecac542a981363b8486d84c3189a026424684a100ee0aa41249495012605d430f863d2a9e512aa4ac2010f2e29aa626c5871899512e5f0944aa197166404d8ee104fa0f1c86594938b0229aaa3acb13161e5136a63879d281325fc60b9576a1b7072c86d534ba85a2c72865c09b1dc2432c364934b14d54dae0e185e4a6972c4ca638587161e1e746b88aeca1b7070c30f50cb81363b842508a6b1626203c04c80770656161c587879d130225fc6388c172196187c31e81c10fc2119c6d8954aa197203c04c8077065606ec233846907c2502484cc3a126d52f8686d8ae68d1356343ee459984fa1a3c24685990d8a1b4c5f08581093e2824a49934b0dca559ca4a8d3b0b02282433a85bf0c7a4d2cab386e50b2617e434485e90f320cb4a26947504a60d1c4c3897f138e281c51f8ac115662a1c55d8ac5243a29bc0598d17182e3f9402e8dff05ba432c427d0991f02213c425544d8b0252d4a26534b8e6a4d2c00c895f243a4f2489b94e112e9524e5f08581093e09f42cc86c50da61a3c1e38099034a524c372955b1a7618f40e0879928520cb451a81ff28ea094c885958f130225fc4c489c7140e28fc5608ab3150e2b0c54e8abb158a0e241578c71182e390440f84271e92420488a54938b0229ac50484c30e321dd43b894b91a7618f40e0866308ce11a49cf838928ea094c4bf9493158152e60e181bb297211a49cf83890766094c6308ac1158a32dc55b5495ab5e3f2c14a8edc97c31664369827d078e1234a6184a1292a1b8c3748fa50e321dd439985a92b0e29ac2b4858728960f84a048be10c3e18f40e087dd08d226841d08c7126d71f04a784be1a6d6512a2ccc27d0d1e0f1c2cc8be10d923decae08581093e570c3cc86c91ef61604ae39475297e25fc7f28c1716965724372956712660becae295610d8634eca4085b6ab931d14358921d19be4f22ae3d4b51d664eac9fc959f128625d44a28719072642a2ae2d5af00f255a476e55c384fa16645f086c91ef60f1cae0849f0b02069440795c30e3250a4a3a945f04a626044c3897f1312271c5038a3f150e2a745628abf18e23a3c60b8e4127c644947a493130dde4452ae1c0992ab628448598d3aa973556c0b586e129715706a6194952b461b8cab1925b101e561e23381c10376187a5f0c27d0b320f1c36c94450b02127c5049587101e09ec0e887992b8234ec31e95c50682005c18e846307122f845608ad3160e2c7458a855d0e36570a5f0c79d17c226044bf8c71182e56345628b1f15620f9cac955c58c7a203ca2683472ace006438c82f908c60e245f08ac115a62c7458a855d2b873c1c5a14be180ba2b1458f8be1156157060c78ebcab7f50dc8bd8f4284f7442c13d8466a89b3acca2693aaab0f160450480992b0e1d5c4078d3b0dca1e640e081ff054a0c8c23355bb81ea16daadcc5e9136a1792504c4f1141155a614a955d86320b6aa70c337072655a2a26c9430842534a4f8c4f113e150963248ab698cf561ca1b459984fa0f1c1f085990d923deca12849f273e51d4633945ea84b203c1f0848d29861284ad186e300ee5024535871924b615a42c3944b284a187c31e81c10fba11a44d1838912320174a705425a896203c9b5c1bb08d20e84a788f09289a2b02450c2d10831166613e9445093e4dac31e939f1d1a0f84aae89e714be2b045698b1b160e2c7458a855d0e3610847d98f13284a268c4d089a50de2466c6e788cf1d1e22847b183bf0b321daaaaec63d273e0f843ce898112fe31c460b955d2b1a564aaaed55d00ba564e3e08b1eaabb1f74a4f536b8b02186c30e84f12b0e4daaa49c05d16162bd456b84ad1d2951761c79132a88b530c25094950dc61ba4ac88075003a564c04d8756a843161c04d95870cc618729b5c1932b494bee3ce89871a2e44d65818acf207651142674ec18c3a18843328ee09a23129c59f4c139566399455d4a29953e3994553427daa1a09f2359caeb1b3a29e21e1c7f92ae2187a15ec76b057a1d8a13ec3c704fa199c76086b31ece34442b487970b02161c2c78a2901250f061e19135078128a6347848d09421b64a6180750dd2187c717828b02b606ec6098b1b162e2c245798a2915a9304e2f78c1315a62c1c5788ae3162a15742568d911852133a609c79d1302261c6138c71119e345c6098e8d26d649c4ab68d91156949c67188ab698270e7caca809101aa055c6908049158e304c5704ca199421ab2688c27d0cce18740ba809302d649c42868079078e3b04359955b0dc21c640e1815b1ece069404d868f091a1e643f994290db2130c605824d065a078c15792fb0646012416d83e11a225174a1089e7144e297c5608ad3160e2bc42ae84ad09ae23dc47a8c71119e3a548cd94bb0c8e10744905421a8ba1e744c0898718e2233c7478d17234256fc1e183c105d20a4445288a1111e083493089c323354dae5518d9115411ace333809901361a3c770861b0f2e16042c3858f0ff2024c3a986b30942080403b936a9d83199caae4eb7802e05bcac080789897008c4bd897512c2251c514c79d0aba12b475b427da92650842c0827d168e127c34783c7091a1e64adc95bb0cc21f9ca4d95670dc61b94abe86170db23b040628017145216dcac082f30bea01e41d581df04fe068c02483e128ba) (ReplayFast.packedGroup 6 0x41b447b88f518e2305c5e28f490f7a1f743ef86ad0dde109c8ed547580162aac5538a8514da08c438d839128e310846eb8b42a88b5294a5b825315662a1c55d8abf284312b47be8231259f1c6c3564e15874653fa633c9a31ba641624e0cb27093e01a436a86c70da2213c1e38e1528c6319c2f685e71381319e2c085b70b0228246338d3b0c7a035426192cf28421784ab5847d25be04e4ab382f9075e1c6423083e11d1a52943ee89a31172094c5438a9d07160d5a967c5811412319c69d80550cea07040e589c1251f0ebc0ab50db8b02557c9ff8ee11e4b026ca1b4e15964e127c03486d50d8e1a3c42783a3296a4e7c1b8836901ee0cb49d5928f067e250c4b08947128a25ec4a484ad08420e449964defab22282470a4b2780d21b1c368868f109e0f1c8b88d19288a01dc03a8d190daa515ca6181010daa0154368868f07462c9c1b6955f0b0e163c07e8def0f52051c234832b05e60bd410094669bdf0e8c6248459259e436c0ab4b278202144c1b7858f2abd213e0348b270d8e213a593c0690ff6409c3e687cf0a3226cc16a9170909f01a44278581078e1a3c24f879910061fcc3f886670cca37bc5938f25266e182ca3a8b1128e22af2593c803283a1ebc593810111821882a38c68f093e200c6f783c70fe21fcc33286610cce18f49b785810f321b543688f25266e182ca3a94712907520c5555475ab22558c00b8346a8e32aa4718899927d739047abcbf9159d3c962c085b72abe0314ad383470e9200626f7cbd507464e7c2d88370964f1ea43f987f12b4e199c3328749118b005c00c8346909f01a41e3868f0da245c468c94c300ea04043cc88030fe61fc433386652b62568c3a9451386de0da41d480fc82031e5c3108a6b1d7901a608080690c4e3462154c71f124101a608085190d1e01a43648d190b660aa442782a900d21b140808d190b661604364941d0a321a3c246851304a652945598a87157e2a74826855d1bc6261c31e86491a2e2adc46284ce8a272c9ca5a939f297a4ff419f897b12c23d6c01142a980d2040468c83c70a262c3c1e38101283a01a468c85130d8a16042d986c90a321a3c154879d1302261c4c48c711a2e3904a8d8055091a2a6458b8ad517f2157431e906d0d061fe48578a8103a21d2cab88d671eae0542289cf670e8227b2154c581296a4fe4759957d12dd01a62898101283a1464347848d00d21b4c68c85b30552213e5608253296a52f419f897485534cdc15485bf055e16042c985f9064e2c9c12994a5138e281c51f8ab3150e2b0c55d8a9d209a0e644c0898712fe26246388d17182e39043e087bd1e92020c1f082db1d1a515c14c8dff103e250c21380b3109e216a593d4f729790aa6157879d1302261c4bf898918e2345c60b8e41221e0c9c1548253294a271c5038ab315862aec55b87c11af6333c324872722064a6a154d4b5273e52f49fe82db067e024c04b956f1bdd01a62898101283a0f1c24682a9160e2c7458a871b1a322b4c31493370aba01a440786d9160e2c7458a871b16362b041918b2707c234da034cad300d22bc2154c5130202507428c83c7091a346436c86290b664cdc12682af101e0aa41918b2707c23c245618a2b14c62c7c5848b1715aa1c6c6f1855d0c9a193c3ce898712fe3a3c60b876b233e3c92593c27b08c60eac0f08fcd01362c9c26185e285531e744c0898712fe545c6388d17182e09f43e0958305522adca818aa298270e6402e4513878e0404a0e8d191eaa4cdc2d986290a321a3c2468c1315a62c6c5838af1095a51c43698a970462144c38c93eb0d5a4e7c4a68c712a4151c65838ad3095a2c6c36c8b150aba133c47b8c712a2e5482609c3c70202346499b86290d1e304c369879d130231c4289873127d636c458853eb864e2014233846305b64fac15681dd0765144e40285090fea14ec28942ad8e7e1cc439e801905594fae1d08fcd13a9304e1e38101283a34647aa85b30a32123460986d89eab3d547a385470985304ea8b879d1302261c6388d1704fa560c3e082a914532adc7188aa2855328a41f38c1284fb2c245798b171cca2b52080c27d05521f5408093eb0d92565a9f5c101161e09f408082a91a1e52e2080d3eb1ef61b2413e82a90f9a1f541f09453081e104420984530a1a127c94486e92b46094c00e81ff1d1a436c54e81011d6a4ebca3853eb84fa0aa43ea93eb0da6511424f8c36a7d7343c36c459994d21aaa154c27d0b320aa436286d327d537be3ce897f182e37bca4a53eb961e2c4c84ccb031bdf2af4a708a9285530aa42cc827d078e37bc84c93eb28ea515aa7ac5df294715142615409a98e50229f5c80f093e161c9cf93eb04f656fc9ff53eb8d1e1234a7a8b0f093e52d42c385bf27d63f4c08d87a712fe305c7db863d29462ef42ef54f58b7e2c6458e8a9b15ae4fac2ae8a8329e31e74602906ca13337bc58990990c7a553a84cd4c30b0e186a6f7d09928ea37baa4ec38f15514dee9cf937a9bdf1a3c5878b13294e127c5898581273e527431e86751f6e15046f7549d8b02528c24f949d297937be4d18def2991528e19f94a2a13351d4250807529861a3c2468b0f162653d43ce898112fe31c460b8fb70c7a187ca1b8ebd06de0db41f09098a8eb1b24a3a54b9a89a2c4aa49cabf00162aaa865c0c900850aa62cc827d0d1e)) (q (ReplayFast.packedGroup 6 0xc1a9c2c7d509324e12a5cd4b9159d0c5e3ba848114120c5caa4c6612a91553e086935aaa931234a34c49d2a810c5e3ba8481141216343108a6b28d20c5aa97d2bd07ad51a60b89468aa13203cad45469803e1234347849d0d92126c03c9135161e3f9c4c08c272a920fec18dc2932ab90c5e3ba848114120c6c31b858d0c4205c453583c7091a127424d86d92a5e01e400d8317271651a2a5ccadf16062bb4a54c56b1a8d51a614994a905b5423e12294ae86371dd4240858d0c4229ac504831a9f5314ec2a48788863705c4246868f093a126c03c952f00360a4c18d83fb05b528262c68a6b1412564400d4ca195562bbc5708b7714f91dd66508069211e1dd47d4535596062c4c5678aed161a531c7becf7d17ed1dd60348ca1211e1dd45f1862107961e62847c775194201a41e3908f29a254241a19354a11f2f8c03394688eeb3284034908f0eea3ea65d187988eeb0f1c0348f591f5218f4847877529720f1c0348f590eea32843638a092aee1e62847c775194201a41e389491f52423c5bf9397012a025c14d86e5243637aa847c63d1f520f1c03489490eea423ca5cd4b90cc255aca19c94712f650cc011550387aa1ba2a19c48d0daa25144b0855d095a08c426788f5178a3204aa74ed39da61ba2847cfa9078e01a44a4877519421b1c5048def2986185c1ec834524fa024c33a4fa98da21dd27acd2c10c2e144a625cfa9282637b49e4494986863d623bac7752a0650cc65083c300d20f1c246868f14122524369908f2b0e1434ac386170a26312cab7d5870c2e144c504863d2aee0f7c14d82a100f20674abe956f299d55f64ba8959128e008c4b9838f0e360172abbc34507920254993508fa11e53dc625c6612ad6312aa7bc63d164e185c1ec834521b225d40118973071e53da4a4c68f0eea540ca198ca100d20f0c1e3957d21a255dc4a4908f86860a8c7b8820092932824ac784c30c7a423c30b94c307b20d1486c8975008600dc470892f128e25144b9896112ee3f947f394d3046210a42138cad00ba1c944908fa718c225248c7820b276d423e9708a6b0dc6423c4ba895912e61c64609558f8c7a1cc433386612ad6559c4bd8975128e25144b084ad0f3a261c4bf8b91190235a43c78d46aafb1dd4a818ca100d20f0c1e395772afa561c30b85130c7a1e646dbc345079225d44b98fe51b6e1b92ac3c621079b0f34374557d9942282403487310cce55ac3729567012a28d43cc5577a8661b62289c3430a2555be0e580d2aad7199c1a2817900de533a3bad50300d232849cb829b0d1e1dd4ab5942a8eeb01a4a818ca1272e0a6c372868f286655bc16d87750db155bea818069194255ae1fd9396847b08f41835563a98e1f72ab0cb4b26b54d9e39f880526cd553e6a3878f0d5554be32f9540aa13186c30e850d02e201e24e0c3431381540e0348ca100ce328403494d117c651a2a7fc17707bd536e20387d4a9733dec1e3957d0e823d1c2605433994201a40338ca1286601a490394b90d921b141e194db0c7a1e641a28975004625cc7f294f79dea0172a6dcca1286601a490394b907861b245bf9397008e25d4021897305363f9c372897f0e32305c2f28d7b12f552e61e387411e8e5422a57c5450a921b0aa19cca100d250cca5793fea9630a5c10054af82f23fa67f48798a86701a465086c5091a530c9708a6b0c3650cca55c799290b0d0ca3c54338f320d0ca6d4ca18b0250cc363858f0b0e01a424686d10daa530ca4292c10dc625849c7897b0046251438c84ad0aba08c46505485a8661b1c36883c7295e52142c3856916262bb458191c3959e470c58654858da21a3c3cb8803295530a6a428c29284552ae3f987f10cca3f1c3a954a984d20c1aa3cc095012e024ca6254338b1e16042b4848d2952161c2c094c300d21234a3c51db87b20f7c16583fd00f13da603c89c187f64d52289c2a307bd0f0e03483c7067a0f0c28985190b664cdc95e8f6929cd144e03483c30a2616c44e04ce7867a0fe4a1c49c18d1e127ca73484f9f763e9a289c069078616041e385b701f203c419e849f257a01e44e083d687873464034833d23b63ad41e186c70bdd0f0e034833d078e213c8ed8eb525c2128403a868f19ce17bc36886d50a2652ac3cc83e129620f0ca195479a582550230ac61507bd476e03483c7109e4b84673833d0d1e51e436886c70daa45c403a851307c2476c70a87992867161c5768b111626531c7058d7aa3b70cf47aa8799295652c41e1c3c3297208021e1c3cd053a0f0ca1991daa97309240fd8fc707be18543fc54aba5c24b04374897912c2251c011897b079a187c31e8d7ca8f301a41e3884f067a1234a3c848d295654ecaa054ab8b0e5502a3cd2c129561e62a24d4790031476e3338018a26b0cf41fc94489f531cc4a094e15a582025c593c6e32b221d5a4e0c29b2a5d213e19e850d257a1a3c1eb8ca729ce05e43a7829b052e528222cc09d1f5104e609c8460849f1604aaf85b680d301a422c8b270c4e093a22fcb9d2269116603486d500aa1b1c368868f109e12345938581093e2704a0e85b3266e0abc70a94a5288a52548ed83af202205640aa845908be045416d8fbb0532529aa4ace8d15862c2458b8a99155e552c118871b16860e2c6eb51db9d1a51d44e38a3f15662a1c55d8abf153a29bc2ae82310e36) (q (ReplayFast.packedGroup 6 0xf0e18b83c30c4e0a5c307806908fe18b42c682ab0902188c717801f02f631340dd8099013600844d98519078e123436286c92a2647cc9fa87190eaa2d4c163846123260e249a58b612835183e1e38317078626cc3078407055e189c31687bb052e0aac28c848d0d1e1b143648567298612843119515003e11fcabe913502ee006c290854b0e321e6419683d505b60c24aa085e512fa04140918c95144e2b8c54b8ad3162a2c74556855d07161dac4b589711232374ca488e410b424724214868301c6297264acfe7130e3a3c64a8ad722da2c6264acfe7130e345c8878fe51302205cade897f1696305c7478c270fba1f7c0dc8c950eca1dac31b85a10aba2a7c07185050de932567f28a23152a2b8455585a126b64724071822921a9216e722879c87870a5c1558317078e1b24a6b85810b5a4cdc24e8069078654ec64a861128c60a6c42d4c95862e535c14b849d00d2160499b86c50556188ca8a817929552d86a88879f12fe305c5a58cde852f541c68195072a1a0a5c034801f062e541c31684810b1a0aac311817b0132026c4d980210d1e14646878c370db22c9c1918c94852f0a5ca8695068c1f1e5c30791e68c6f157456342978d1e0a5c15583170a3218dc8b894c30b1a188c68195428f0350d4a41477fa98e2c4a31bc77f0d1e0a5c15583170a321e044d9862d0636530c25085672a2a163423f86370c46152c0bb801a8f030a5c15583170a320f1c246878100f205c40d0923507b21e5c1a183450c46528427984f1054250747dd80932262006478e93bc8f030c5c14b85191c791dfe347829705560c5c28c94c30942163423f8623032a05dc03c9507080e19c43bf877116c21e02a83c29729af0c5c28c94c3055612842c69544a88708c45454ed1a8861ab214bc2ab078e0a5c768831729ae1b4414b54e5a9ce0cf4164952ea9bb1cc45984297862e189c99b8581055614641e3849d00d253745889463161e05e43ce898118e225bc1a182971b620f5aa6ed33705365454308944aa9af4cdc2c082ab078e127403494dd1382535ca3154ddaa2a0a6c30884f11f6a479cabb83da96c30a4c5b054638c463ed48f383452941216e99b86e90c223ed48f383db068a36dc4bd864912e5182616586e888bf08c454942ab8c12117c331865f0cc20aac42d83170c1614641e384a10d1e1b1c00d8b271a0618ec0cf81a129ba541ca3154dd8342066c91a82f31eb11826304845ea933157456a4609862e4cdc32f82ab0c1a18241e386c70f32127466b80692b2e3ed41a2809488bf0aac681845ea8672b3c5818d7d15bd30a65598ab51afa2aea22fc3170a320f1c155845f286618ec0d0819f0cce19943058609091a1a3c36386d50f3245c400f802100365644a4c834706e20ea4614549980aa066c0cf923505fe3e7c3f887a902a230a2a19c85b062e4cdc1e382ab0c1a182431e86c70f3212740348fb5068a50ca681c8091a053e9656a8bf9162d3d6623387ab08c1117e42d82ab062e182c31e85190d8e3eac22c86e31eb2117c2504f59862e18341e3849d266e01a47da91e7068a3e9a42dc6d105573e94a6e8661078e0c5c30682ab13663d64ad1885b2aa5523617f82fb0d852e8633286672552006a42dc40717410aaea4c8fa51eb20c5c306863d0a320f1c246863b033e066c0d082ab2a821984ad1880f0d1e2c4c42d956b0d92529c1b88fb70712523242dc3db05e6119a155d4dd1f4a3d64ad183170a32526431d81a1033601cc0c080210c1a0f1c24686d30d8a216c155955c90b7198416e83db194e0f64179832d08c20e241d98123161e18f47f38981102e56f45888fe7130231c43e087bd05862624720897f182e261c68b910f10b628bc56b946d0cfa06ac94d485b943e37fc42d54dda9323e94ada5499893a3d62a47c29328974e2c1ed4fa59eb20c5c305848d166227c4ac887192b46006c7d2944aa327123423083892326506ea0d8b1ca327017456084212325512e333863d28961f74a7289a29f4b3d6418b860b2b2227c400d866703822d4c1e393370c4e0b2c1638fa5101e119a7d2cf59062e182cac889f100362d4c99b82c7059607041e38fa508cd3d6618b83c700d23d6428c84a10c1a4cdc7da91e7068a25ba7dac343052e0f7a7acc317078e01a4a0e83c30c1618242468f590eea0d1486c86e912ea3eec1c7829b12f64cdca6e47758c121e6218bc7750b1a120430d87750902282418b94991f6a523aa64c80308ce496c3f84fb58cce1634760801f1f6a01d424080210d1e1e64a648346a91f5264a4787750902282418b95a9013212042c6868f0936518ca64c3a3273e5322ad4c63d2b1e117cad1c65f0cc6006aacbc66308fb179c23e558f8a921d52a4cc77509021634310817114d65264332957d003552663ba84810b1a18840b88a6b291e282418b957d0c7a006c2a4865f08bf11fc01094991626558c4d1848d08bd561e1eb82f308c555f6347849b06374e2c18d8078aab30c84233548f8da20c5e3ba84810b1a0c5c30d5279a4f25562a35cacf15264edc53d43178eea12042c6801f062e523c3108a6b28d555ae5899549961e3474ab1548f8eea12045049549291d356e6ad8a72a91f0f1c3ba83170b1a12045358a090c42007c93c8fb5031e18f48858389291d09c618e846104e20c1aaaec6d30d8a0c842338771048e) (ReplayFast.packedGroup 6 0x2c9c275861328de07349e454d58b1a52c2885d10b13e22c9c275861709e625d41a294d50c27184c95e83d8a9ab51bc0e69140a9a70d0c96082a328c613ac27886e5043201e43ab817128de144a885d10b0b1a163c4ba510ba96236144ba46198ee60234034910b067a1a6410d86190f31443620d94d48c3316342c7938f1c2a008c3ce84eb0c321c6c4bf92bd182e37a4653510b8ee6023488589f1164e13cc309841b28de073400c94e28c2727c459384f30c2e184c30584eb0a2655bca7b510b8f3a1dcc046806912fe305c34c910b0b1a163c70a84f10c32443415185130dca51bc3ab510d8b1a163c70a86190f2e080c4ac894700461c6c3ef841b221a0f62885c069011a1dcc34c897f182e52c46c28e15221613ac27882a304321b949cb80790eae51bc91a4d85868a05e43ba8b7f0c4654b4a3784eb09e201e46c28016a21701a4a588097012a38544a380230eae13ac38d86e50fbe0a6c4c6841b272e01e413b81a10336442aa58c4f309161b8ca36c547164d518e96082a3040213c437283030ead1dce3b98b12a84f336c3ef4c13a66e16ea3b9c08d298e304c3b9841b284d304e31e95488ee71dcc046806918264c6434c821f04ea1e5ca31861d0c46143c40780790342118aa31c3cb2a114e862c6861d0c3605c4273807898272c3c3b98c130806085462583d707c23c245884c4b854e519c3cc4c138ee601a410f86988eeb05e45bf91e707b2188c99b81a10a1e18ea3b9c08d0db1100e0348698878f0fec7b894b0811b01a4369808d078e3c74a4893c92a0e3c74a4893c902ee100c28987748807106ca3643c7811a524478e86d300d20f1c3b9914102ee07342898c13067a329c8f38402982707343bac6990557263415582248ee70f1c04686d300d2304c19e86990446086c625826f0807100c95e941309d61dcc3ba851e989718f4a488f1d0036005ca69841b0f3a25fc60b8c4b02e2100c6534db787424e82609d4911e3a27e431e8b530dca1ba438c86171826073491785131b6e0f7a609c63d0032005c8768c1312890f1e04694911e3a1b4c03483c72282518ca83c33d0d32086ca834d8583923612a31cf1d2922450434c8177131a2d4ca318225085e144aa31c2d504320f741a28974a283005c89843c7811a01a41e3869904360cf48a094632a0f1e64a6bc58d0b1e024aa31d491067a3c744af801b002e4ef44b0879d12fe32043cc85690c92351a8a0c587170536160cf80d2983715ac6c243c7811a524478e86d300d2518c3ce8699130e2e444c68b530dca1ba438c8c1b083645041e381770f2e0f7a1e3c4eb131a45040bb861d078e528691a863aa283257c00c8017277a25148a08960a9231cd492054638f3a25fc60b86d300d2518c34c546b8bca51a608b85f6a8c7161c78e898d0dca1ba438c873509d61f7c20d941d02ee512a75fcebf0449512651c85e4a83b006c71292729e3b13c439986e2811b02345894bc3885a5562046c08d0c7a0b925d8c3ed0f810b96587879d130225fc4c48c71182e39043f087dd05e240ac50f89df16222b3c5e187bc811b2c4c369808d05c924b62da8bb10b750b965878b030f3a25fc6408c17130e2e4452b89df159e2bb45498ccf0c9212b48a48f1b1a8e0a3c0da878f0aee1662046c08d0b0201a44968f1d2892518c69d861b0b7650741724f1d867a160400e817916fe03c478e86250446539aa31c581289234ec30d85bb0d32088c10d874f09ce251aa24d337283f088c34c541d811a01a449693e70da62b3c5498a7b04622e249db492d961e0234369875b16061604496541ba3ce4cda496c79d130e3f944bf8b4b182e345c6428a93155254d419782311bfe109c1c18105125a17a42ef492d95262b3c50f8a5714f651ac025820b25960984189c921115a0c4a1e3cd3b07b60b5499b42e58d32088c10d874f09ce25d2046c08d027f2c4c587879d12fe3204576864929710236369875b0b0e04fc5898b0f160602345bf861b0c3a05c41e39134811b1e7458889891c8225fc5a58c17130231c461387c10f7a020c161808d08361f7c56f87e10e4e193c52b8a1f159e2a4c59c839304620dfc4968793263e1bca046ce3d12fe305c1fc833d168a0f5c0bc8171226a18ec10d84fb054e0b7452b8a1f0de637fc046413f96262c3c2c386d300d20b9430d861d14723ad42c383d1174617742f285f7027e050c885519389da025a7f4c4ed00350b9671e8fe906860b9271ec0771c793fa63ce898118e22c443e0953708360f841ec81950c7601dc27d841b1fce260463887c107c20f5c4c683d902ee18440bc85871fd2078c7b894490a423f9c4c08c710f7a1f04161897f182e3f9452b8a1f13be2b7c5548dff084e0fbc86a4fe99fce260463887bd0f820b0c4c48e4112fe305c15382dd012a122c2518fe9154e0fbc6ff808314b13fa67f3898118e21ef43e082c3131239044bf8c17130e2e446138fe514ae287c4ef8a9315be2aa46b48dff01060fbc869868721dd3c76311850f257a391665383dd05fa0a9a64ac38b065e08c46414b618f321a642c6821b12e90f1e111821b00f2139c4b743c392b2251c4ba8945062f0e4ca0f42ab85aa0f6a034c2970d8e0f1c14b82ab07863d9c3fc95710e961ac48578317091a2d8403492e728d12d8628c8e3b0c1e34642c08fe88c1f163400d81770c45))))) (q (q (q (ReplayFast.packedGroup 6 0x550e05480a50d05550600b9136a83354bc4c89418aa6f47cc3ea490d8d3e171a2afc90d0abd54d695e833d2a5f0f641eb81712a2154b63e0952b83161a0aa89c23104c1544614d8078aa0f00fc01e86aaa9fb26cc9cb4f878e4e3b9240fc4eb0a3d11e628387bc8813483c3e0413f8a62170423c84b2811b102409f82971f0e1bfc04686990f8a207ca524f8788122c4a3e2d4fd2a0d102609f829708123e1c37f86990f8a207c560950904a51f1614b813f1f0e1bfc34c84090f8a207e10a821f251226ccace47c5852e04fc7c386ff0d321f14a6a8409103e54262079507844626cc868481f84061bfc4c68fe51d1a1b94374871909d613c4a2987571366189c16e82af04321e74a49950f012a26044c3897f04a602cc61388171722305c5a589c7140e28fc55d8a9d150e3d8c93083590462207c0c68383036a494c87754fd85aa1bfc10d91f309d64a22a7bc79d29c7261ca58ce8f289b2c3481d87629f0f3e1c587510b871243fc7e9509996862afa7c3c7c508125132739c39514d9102609f808d187a102431681710f8a1bfc5878d1d2326558c31e841b1f0e18723e2c13f052e1c2404687c51ce61a64111821b13664a2486884eb23e539ce587813f0e12023436990988f8b04fc384808d0da60a5ca2b87090d32442c3e6867105aa26ca09fc7c5163e04fc562829729c62c4c7398221073e1a64a70870123fe1e5c9d5951709e6067caaf4e73963a2ac4a4f94cb1ce62602789c4f329624c0c468c623032a47fa3e2c8d1160e1f1458a871b027e2b0458d8a5f13ce0a5c5a189a1134a31c474794e3049a2b4ca958221161e1a6437691ff1e261d940c08559061246343df884307c222cc1cf94010622538407982dd067e014c97654e38f8a1b62a70c22123ba1a62a69c68d0e024ae291bc68d0e0247fc9cf90ff81e60dc2790c6850d4d2c8e2c08b2291a3234409f87c5052e1b647908b09162e552ca744f21844248da739c81718e24dfc9958bc891a31f1487f813f29a63a343ce842112fe305c3ef90f31e4226046388cad07ce4dfc37688d0975312b47398ba8a9a704fc55d87c5157e1c6c54e838f0f3e25fc60b87df08362b0c4c08c7112961f1436c829726321a64101827524c20f844078462a1ff04fc3e2944c85df312c99b82ee9a67531c69949fd871e2a7a3e2c13f052e1f1437b89fd21fe1a64111821b251213cc9d589730b1e1e6287fcb1f158a1b4c37b829715620cc41f38699163a2a6c55883990406310a4fec7c50dee04fc14b89fd0d32088c10d928909e643fc7518974a1ff0a5c4fe87c50dee1a64111813f04361b4c94484f321fe251ca708ea31289251e9c78e91128d304e2c080f9182543fe4a18ea38b1e3a424fec13f0f8a1bdc36989fd16362ab4560833107ce10844688a97071643fa468c8d113460efc3ef828b1d4527f609f87c50dee1b4c14b89fca99f0f9c19883bea5f3212c8f1c68723f945de117917693fb3f9c4bf8c1713fa478c55d49fd93fa2d0a8f1ce8d1fca3f9c4c088172b7a25fc5a589871722281c51f8a87153a08c440f8383084e478c4fec71913f9478e02e86a921121ab45208685102a02d48d1cb8906b11f16589813f0da64264587477d87262a1a14bc68b052d0b961f38d3684f72af41f38aa8827f023434682e50e0247fc381813f02e20cf495e8f9707ba1df436f863d0f8904fe04682e523fe1c0c380813f0dda09ec5838b15163a2c6c569871b221b1ef44cb8e498aba468a13dc1710dda4e2c13d877d0c7a1f1436f84f109e6512c1ee922f083610b41a194e28f8b4b8431087970b1a0f741ec82a322191df69cb861f0f2e1b7c1ee427b8db206040cd862901a2203c3ce827b130225fc20d842f085a309c6388b4b0efa299c4f78a2f16162c7c56b8ab1293e2c649e487c516da3924197837f1bc614841f681b7047208dc877477d8f7a1df41c78aae8efb1e7c4c08c710f7a2c2456a8b170e361df28c9d4c70fbd3ea61fd8e35859a0f5a172c2e5161d1df62ae91e285cb2c44716808c827f023437686f70e1a1c2c671877b0efa0b949c58171189638d430e8587027d38d60cd846b07124be4a4542e58c7a0b945894c4ba66e34ea1e1c8051dfa51f218bc3c3011a01a434c83170436312c21b84391c6a533c5bf4e35a2624f4a625c0690d320c5c10d822307f20cf462583d6862f01a434c83c30da6023418b8805044a263421881f506860f7c0bb8fa90032199471a4fa98e7e0c8418343178da6263404682cf05aa086430c9131062e20147d44317883610dc21c8316a263464ca44431792be44c489b831721d93ea64c68619055627540e3863d1f52198477e87f112be44c489b801b277a1c641c987a32af225829c9c66520890f0e046880507854bce56a84ad15e53c7e1e884ed0c4538d639e87f4878701a434c83c30446086c1fc833d1c6a39121e1c6d3011a26341e1822506864bcc0d08079086214541ef93670c1a05dc78f87f4a5e70d0c9c943c38da6263404682cf05aa086471e861925e6106c21b84390786006c39e84ed0f1214e482a52f3855618344ea510b8da61dc46c2c98d0dc91dcea7e87cc811b023403486990ee6087c6c247738ee61b626c2c9b326a11dce687808c8c330d149794613883650bc64c408d80d202343b994d322161864a6a8973068a163c0bc8d8513e2) (ReplayFast.packedGroup 6 0x1bbc5a74f8f8e8e3e3a975c54725d509f6156827d0db13abe34284948193032475786230a1e1872abbcc710a86026c14b9577290e1ef437686990436546aabbc6230c360654ad2427d84fa0a5c3ce898118e25844588546ba606486671e88d09eab0b245a9481f9eaa507471e861b0c3a070ca24427d811a0a5c15686d92afa093440f87490e8e55747aa827d052e02343a38749055a1b64abe955d1eaa131c4cf879d130231c490c808d086a0a5c15686d92aba1f043de83e10dda4c6434c821504ea4a2423084eb03b601e290cd577044248627aac08d0b0e5074b0188d1098651ac7aa48d189e64c0c46893c0aafb1604abe955d843e41d240fd60f16220ab440f86d8a2731a14343881516ca44e42e3481fac1e02341568297049a58242b2955d098e207c13ecad516122bcc2568b170aba298c51589eb15ca1e744e8898712fe0444086810f1a2e2e44640827d09aa57dc247804d0c8e2cfc41986ab1a771a1c5aa481fabf234ec40f95faac37056c1e2560fac1e0ab43ce898118e21b6414b96118f7a1bb434c82212a35583e14b808d055a5824aae84c7133e548c36c4eb7aace3adc04a42718db20c7414b8b710c76066c0ca81a104e2118431186df263155de00c80172aed53861cf94e0aa471fbc3fc84350866112c22396171202006400b868d2a45557604685872ab9582604e84f12aa61bac37182a503fe1c0401085671eea3ad426255f98c524cdc8ff907505921b92af9cf611751207e0b591ff135a207caad555d9e8e580c219941caaa713c44c954b9a3fe585a95ac39f04260dc2922c1111ab14056a2c901496e313ac5b85209886a1fe26c6c433086a359a6c0c32308c11dee5618ae52c122bca3b9c0750a3a36323b7cae515e6353455742ad811a0ab46c09611011a36043b982ad0ef648243b787730e621bdc95a5209855a02346c093930ef702343b9877b0ee2491490492b5a56a5574372914105465512922c77b011a1dcc78e92089b030ab4046961d0cce19944028509161d0c5e39f84330fe90ab604682ad0ee6360431e86650cce198418b879d12fe3204a5c86f72c1e554caf94317811a19843b986d3052e1604b1483170e1a338c99b91fd943249144dc47738e121dca6c0c2ad1b02023436991fd24121dbe18b876f0fdd48263bd8316a3fb1cc437b92b52aba1b9478e82a3241255149de801712be1e74497803712c225144708979095a08c41c9898712fe15ac4e88b91169632046a381b71ad21ab43c8868723fa3cd429a884aaa8b10e404993678b1e5512904c587170a50726c0c08d241236043b9c7fd0ee5360604692091b020c5a904c70d19c605c46254d818e6235fe37b86e505364e62156c08d2c3a18f433286670cc20ab438487fd1afe36044d9862b05a2158c3ce8789130e25fc5c88c812c550ab6046961d0cc2199c332863d0da60a5cb0d82ad0f3a25fc64094b90a131cc437b92092bf21b94ab3850926ce0a92156d6291622160433086670cca18f43ce8981131231c4720962d125a304cb1093370c4a338c193840b0ac60b6c1568788ac5b1f043de86792c3e1bb42a69366ac571c6439f93bd002e257c00c801b1e4e2582b14c5810cc21cc437b86e513da24b44fc561d811a58744ea4edd8376063c76e562184464cdc496561d811a586c14b961d086a10ccb1056278a1e188ab12cab528863f82b11d28307262a32b10d39329f5587e87683e72439587639886f72c2d586e402808cac3334ec4dc81c5286d585ea3796158dca584e4fa8698a54b26cc38892a4ac233bbc587960fa9221dec77e541b868a506aaeec4f12bb9583639f87f0ac1715dc3258b3eac1315ac19b8888933718f433c48d391a6266c3e04a0192fe2d2c4c38b9113020e4c1188337140157562ba85772ba956fe52995bf1485581e0888b64a8371834a0d437b8d560dec444560595762adc55994511a8d360e76e801b1b05580e330960183920714a248622abff0eac23455fd886e3cc404a55fb8b021874a1b85baabf357e43328562a41301d490455f98e621fbaafbcb0929522b92504c4f31411304e0398c12abe7005c00d95f2abeb0e940ac827906e157ce9de895f12f252a44b055f1886a199c3fa499f8b1a267a9a6c1150085482627592088fd71fac9a68622abdf2ff485b45958e3e1d742ca8b38abd30a6caf48b5312e557b6aaf89b8abd713acaaf55e985361862af3c9b30f8e0c8c23155e585f607ec1255057a026415aaf1cb43156d578631587ccabbf2d243ea55dd93264e62aedd301266d35661c78d58abb30a8c10055d7832e06641b555d5846e2d52ae9ce311561574637d900aab9f0d0c1ee50b3839a42caae6c2fd07b1363630d8d8d0c3d572e06a8d869daf232c1c24d398c4e34e499887cd19aa3b5c0c993ff1371572638884110fad571e9c5842d08cd57163248ac8ab871e3cae0cb950d5556fe05480a3149656d625684d4ab6312b47ea55a9a71654baacbc09709ed55f699b8c4b0c3613ac3a789b8aaf33c74abc8018a78300849e055798e6a559a108c21105320b6aabbc9431c622562ab7c4f3132535b60748d6ca01713ac9604775868a1dd48058016aad7503c27586e8aabb13cc78e94910c1d55660b88622a81f0cf4a078078aaa7524400c4f3186863cc2aa4d2c1129213ac9c55545868a1dd29ccd3372731)) (q (ReplayFast.packedGroup 6 0x4dd6a6192e5ab2227d437451378336073a864d46b28513a7630e86230a1e13dc1388e9ca187080c86149539006254a80fc5872c02507270ec331071a245a65fc2d500f11e561c6879481fb030c0c880fc971b17ac9ba4b89a0b22a6a529c32d0f262e341b549478a3a251a4a9c0ad0f65251e28a878c8ce32b9455a8d3715cd09c600f858f2c5e188a056c0ad1a1a09c222fc67125ca47ca1b1c253157502b61388363128e02b414b845f12a62c0a506c00b154d251e1b18abb2c8609c4056845f154e1b5482d958515222bac1c58add0ad62c241f3833114a6286c4ed8e312192265406d80e3123222e45068d9088bf0d8c581827106c6416cb218b050aba2c240569585052e44dc38c87471d9e131c376899f0d32086c4a340ad86c62aec0568e1d04e102b61b18b0306c62aec58584212c8609c414b901f1e262bac056947286c709c45c4919906c63a3422f96431712508455482710b02200c3f987ef0836363c2a1862302b6580c1f388d3197d50861388b8906c60a5c22f89538b021e642c088030fe61fbcb0c8433086a1d1c314951e88bf09c45c491992c8609c45c495850daa0a5c22f94212b0a254c1384b8984e25114b1e82710daa0d8ca2f83631d1a09c4a2286d5052e590ca5282531e5a525ca87871b150e2acc5fb838b046215742f58ecf14de1bb45c48c82a88b09c436a83632c865112b01d645157956162c3960304e155de2c3861d0c3628e4a665497a9262c62940c30104953b4658b871b163d267604d95848edf1dbc540436384e23b442c0829706c6525c13883a31da24cdc13882230c4a4a041b1c27107463b4414b82710b0226742da89b90c3a58643d485ed1e861e641b18464933b09c47689643052e304cb1e9577161a1dfc99b82230d321bb45898acf133a2bb2b23c22326021a62abbc29723fe5932a4bc5b52c321ea43f952819d9a4e7c2d78370a12b3d0c2304ed184e242547689199ac8e2c42768d0952c86466422f827117ee1ea485a445f84e2200c13896430daa1fbc38c87f31b1e2bb4abb894d08be3b428ccd09504e246642c38bf728d61e642f593f9285234c46055199a12a590c13882970daa254ca10513784e21fbc3d4952492a7200cb228d290fe61fbc4cf843508661c643a38019002e4ef489b892f12f225844708037095a0cdc118856b0aba1ab4767894d12a61bc46138c711252243c8cc8d870d0a1a1c94085cca843200c69487f30fde267c21a84330e8e4d5600c9496a12b4254588909504e21b54b2181b796262b3ca638b0d157a287c5498d372076108419b8b4304620fac4d189a5134e374c6e78e8f1c820e1c7f086ad0ed62fe434181b7072212ac1868a5ca4732c4c9aa8aed0f1e470a84ac2710daa0a5cb218f13212a2c5c5798ad51532508458f4f138b0e2fdc78994290f3217ac9fc8d310bc9024619f8090a12b590c13882972c9a1a348ff87010daa48e458c8be115ea2b5c54d855d07464e7c84a837101e62a0a91cd6490e360a5cb2686ed2b8a48e44ce8ab6ab8b571470352398dda48e2b26c69929aa088c10d928909e25934a338e91012959363ab9614ac97373c6288ad90c923c9ab24cabf15de516456884211979580e5fb87a90fe642d43f796031b820c14a0e564790061fcc3f787471b19591640187f30fde10cc21a87472439590e3688270ac83305cac5563d8bce2fda76bcd5d021a0e4476b892aac7325346b4560983ea011265ec4ad1979548e67f8a8c97ef161ca9185de929f253c5fb55e1803e046aabec4211569548e2ee8a3916c1354e2c086271aa542d63f790b50fe54b9638995e084fb0e2c556427184fa09c458750b5a5d6363a5b0c61b25ca188a40fc10d07220e0a26dc21f05b509c6046950d052e0ab413e8b15011a2c6c13887970b1a16042c3858f15c625d485a8a9709b61c643a4881f04922d8410d86dd0401136e13e90b5152e09c42c38af10b022b8c3cb8b1b052e0ab458a8b07011a1fbc3fc84472c2e534c40f871f09b542d613e82710b1a163c4ba858715e21e5c58d8297160e08545698699095a42d438c86dd0402252c11389951b9e1ab285ac29704e21634156808d2c12548a138c27d052e02341389303168e187430d84eb216a1d248a0817502d658f285ac08d04e2186c275861d168e4c0c13e963923fe05acb1f914084e30ab413886d896a30e2c897481f95e22b045838a5f144e279c5569521066226544cb89191b9e42d47478d9116da361c8448685224a46045a84271811a09f413887470e92450438c8b1b052e0ab458a8b072afa2b4c571881f15e2131c4cf94290aba15ac5608a5f144e279c5569521066226544cb891911563a3c6c3931f16da1a1c34282bd16a1207e14b957d103d58fe21987f889b72b0419b856b152e2c6c5838a5f144e279c556952107ce0e2c4ca90c909b6314445580db083e44e2138c27d055a0234b04827124124502138c2972bf202342198270ac7b25d403c821920e958ee3428818ac73556c75b9140ac6f10cc21a9140a16b42d457856358e2a086434c563393661f1ca0f427d84fa543404656319d1e1bb4a26562f8a8613da649cc930fa958b65768b7b14f558ae31395fa82f7026c00f84ed02f6188ab0ed0d10c3a0b54b08c19300f1225e3ff8896ac1f31c4a8d55f78a8e150c2458096ab4b026c04c8752969f) (q (ReplayFast.packedGroup 6 0x2bca9d4c7950c7a4ea4614cc29157d4ea6b25856b1d421e5431e83312752473c45589291346248ca54863d2ac62b5a9d4c63d2751592e75087950c7a2b84573871b2c961f72750c6670cca3a8490e880308661fc43a48abc9d4319943339605100618f4750891da77a10cc48e4ea19a1a15ac40196811b1a1fc438c8ea1095a2b52b2dc4331b3535de6b38d8d1aee1fc2b02c80320475a1421987f10e922b7a3cac63d0f2a5144b029023124558ce33286672d1248723cac3491a1e203431e83310f2a58ccb2d968d27530cc4b4093a8acb758cc31e86650cce5a249de856b1b6a12b4b435633875e2034530825306521b5c4b68675039a58ca530c6650cce5a24b4247958692343c31e8a610f2a596ab46caf515e649c48b98253131e153419486d7182e37b43c550019a9a2a0a3cac79515ea2bcc80092708f2b0cc4b4089eb14c628ac58f8a812a961e52b45cd9d1505596eb2d8ad894c318f433286672d124ef4943968514c20f9c6878d66ad1310ccb445685802e006cb42568990025832b43c017003600644b0491d923a1fc2b42c01912f14ea69d48ad4ad07007c0108346ad0315acb3a567f8aea12bc6da567b80262b8c5608b0715e202b42fc967b161e59ac43aca2714be279c43a567d96aa21e447296730a06157424a487596360f9c34386850ad61f044ca898f133224646288bff1c823644b3c8b6d16aa206440a887911ca21d4b398503198212542e68551035e500ca30567b8026415e5719057158158ce0ee8468a0af2bc42b58b072cea2c6cb19950d163a4d2c38d9056acf3038c2cd563395e215acb3a8b1b1a1e2c52b10d66b163544e63c79138a8e71f64a395485868a52123e5c7cb1f3957f62b686048eff1d6c3bf539b805e4e6aa0ac3810222043ca0a512ba05644aa94dd02b253542ee8d090ba8a133c7428455e78b0258823bac1790ee9330601f8cc099070e5c64152db8cb24b6a779c4b11de5561e01795e68627029c1894deb8a8637aa9d3c42d2b0d391619e8e44878f0d0c1e347cb8f964e9a982c231260908d6343823488bf58cc22f510ba2163f92a72c07729c9436e2d990daa7e700849f952e780424b1a838c66125cd245e19889169a5734ac83855c98e9257f23bfc69d0efd56be0b895aeaadb0cc4ab647b58f6a4c0aa9fc1cd2a7d511e19f9446a7370b649cd53098a3a4c2294fc581253d455e1cc9156a4eb113493a54819016572218bc805062d4ec62a29480a58b0cfc9d850e7813a439a953c5b32589436619e90d8837706ec953527f890249fa017c2d9005d59de5ac883b167208d45aa567586623cbc71856738ad6352c33c86830c960762b38d181092959be37f8694846b1c7c11a86a8acdb1c7459c4f1d8dee3c72b35c6ff28d71a4c9bad3750d29466637f87c50d29407e1d883a928ad3db62c68bb692a751645778a7d286a3672009cd0d002524963c689250ac506de7b68ad8802706dc0098953075a0e8c2c380ad28ae51acabb8799176e38f40fc82249ebf5914a2b49539006254c3f790b50fe637043a4901e92a71fbc3f993930e7e407a0dbc953036e2c42789c6931ebe122a0dbc953160606dc4a9c013015a1ecc40689532332161ca3595771a323c4a0dbc953002602b48cc87b3101a1edc2f58053036e599695d822124e70a24142831d049546668cc8b11015a1ecc4068da72cca466600980ad0b0e51ac3cc8bb703f20d1c2c380cf019631bc9394ff98a221a4a009c0ad00260e8c6d391991ff22c245728af3162e2c7ca20856b20d13fe605680130746369c8cc92bb1ff22bac5778af52cd31c6c5098a4b13a62adc69b8b4307d20fac4d189a11b9e31c43de8aed0dda1bbc8f08695107e2a341118dd921124f04342897b016620627fccff9015a004c8cc958d0746369c573966915b135ae2bb8d6aa577086c95d5669956a2b74b2fcae119fe592e4d18ac70e36592a7fcc0ad00260e8c6d3919916162b145f08ae71632597c19b8ae714ce28bc4f78b0b287e2b5c323864b0aba12b47fc565f866e299c51789ef021a56d449185cd095a2b5aadacc2718e224a46c3919b0d0a1a1c06c8b54a33302b45f380128ce356d4585401380262c245728af30ad619c458b9199163e51048344671802602b4b228b10802702b4009965f0ce22ad455b958d158919c6009965f0ce22bac5778aa315ea599e38d82e48ce3004cb2f80ad0ce22b74ac68b0a8ce3004cb2f8e8d015a56d4338958d8ad61924987958d1af519c65508ae107ce1c6c33855b584a609345f089ef145e2b9c5588b191c62265448c8b9d115635345b686850d0e2d54419804d15ae1574ada5665957a2c4ca639663968659864d094f398e253cab2dd65b15cd597e056965d9006370a009c0ad2c8a004ab2dcaa12afa29cc67f8dd51ea5004e55e80ad1d1a004cb2b5659875e1ecab2bc2532cab203463f4013901a1fcc18b87b3272610d41c483af2c3e006c80e93bd0032005c943801312f15916b2296538dee1a4c34a94c322c5594668c861aac9f1bdc34986952986088c10d9288ac8b1bdc34996438d2a530c10f821525113fe6b1e893d132a1a0c3de9195231a07643778ff8ac7b15ac48c8c511b9e22ac6c385cd0d0a1a1c05a8b95102a1ab438f8b38ac071c7c52e560184362edaa8fc221260e47845db8797288b1c0c46854218d26) (ReplayFast.packedGroup 6 0x56343cb8343068a518c4b984f32a8a47fc0b886230c7a415aacec17123fd56363cd85091a1a421c70a938b2a5e10bc216946320ae4f2431e958ca8c75674834508785460854805908728c5563627894872b19385638084eb1c2a521c593559d8daa15ac7508649261e248c6bd85c70e3650f2805c7012015421e8ff938b210d563630d862302e218ea834c56b1a1a2c7ca209068aa8b13cc7148fab0dc5549ea07890d2779547e575823115de51cc38d89a31ba6373c70dce1b06fd504619e82a32a3e5044399801902ee0f74ae892bc991715ac645551f8e6a0a84a08540f80de0064a3b8be8a75301d40398716a71f0cf410d95d8a6bf01cc1118bb8a56f4b844b952a5875249c270ac70109d656445938def2a4e138431181791c294a8e36a83a7260d49c619e92bd257e0dac11180f300f148e6380940ea3871a640348694a33318441ed47eb80de45cc21c895f0cca1d1caa984f10fde1bac5d9938f0fd545ce03789e917d2257a864c333203140f663d84b4a05740ac33c8529256e1caa811c6eb290e1faa80ed1e7054d3c862578f209f5f12b47d74fa18d261bb47674ef3891a134a754c6d1228d366e33384390fe535de0fa824a9a0b075c33e487588722fa2037c875068a05e40374be982ee144c486c0990cce5514485c4f30c1d21d63a482a12b921e5627986ea8ce3201c95292a28b8b1f843ee841b0e323cc228bc1112b351426338851715c62bc45838aad0ad6142458e808d26961714587879516363a849878923121a1f722e2c5170a122c74560934b15e22b8c2b588748a13145c3388aad15e22b04a868b0712162c3c2848b150d0e1a143c88b1b15c615ac5138a5f13ce2fa431e864b015a341454b82311aee29fc2e28ea11186248c1c385cd1b360e8495d4ea1984e31c496a8d909b372b0452f89e7083610749dc87f916ca1d24059914112ea163486445c58c96191c2e2810f2c7a2d544ca919a9aef08c42b58391021a56d446183829a0b0e7ca8f4be99afa2b4a284c8050e6257c4284490b95c62b04a868b1b0ad62c1c5138a5f13ce0cdc4948889124624ec4a68915131e166c06a87c5162a39ac3e0918d232a1bbc1f08b5928022a5c5f485951bb11f1640287c527263bbcb1b960c8f8b20143f993932c6d1e5637f87c523320a5c34c45178ce2004c31e8d0d0a2e1e5456e8aeb16123414585890b184e31c46c887bd091a1bb434986d12c9a2c0a485c9a12b151e5633885170f2a3434009863d121635dc5798b1118525a326bbc6710f2a145c6bb890b0f1e366c55b8ea11569366e48580131f5611643c7863d1b362bd45778aed0e36381c37689f1164e585459886e509d627d48b84d9b9b363a860098fab08b218f482b96490e3639fc8e1958d2b8a0a5c37696149b37407456c4d778ce2358428b4d37821a3e82614c6d12c9d242e68680130cca199c40190231aee004c33286670746369c4858803123a18f463e82971b362c3454a8ad1287a08c4a548923124e31c45c887bd0d5a1bb438c8a61ac2e1fc228bc0130c7a2a9c54e8aa31542145c5558d7d153d1e56009863d0f2a2b74575856b1a0a2c2c55d903d2b151e56009863d0f2a35845308c29156d29866868a611ac2004c31e8d3715e62b944f58a63163e3b442b587dd1de6268c6288dcf0f4a3a842e34d3794c2004c6b08fab08b218f47548a4b15ea274c5098ad915de1c6c69b8e07066e3ecc1f483eb0dda1bbc4d1883b15da22ac84b961503c601a4b344ea994c2004c6b08fab08b218f480e856b22e61b5414b90571d5248e4b0a871b1cfe1bb4ae25173ab1a415ea1f8b18a03b597c57350159232166a530c0130c7a1994333880314c24ea41d188032c0a24744018c7d1d52366e6be96870866366ca194ea9a02a2a54a1e963894c3004c33386650c7a2984b199689277a5a1c2b5833726bd1e56009863d153a2a8c550856b0a2e2aac754879515613aa600986650cce200c80e90ed1d521fc228bc5170cca199cb4490ec9e0b0cfc04a4ea1895e2e543544e059bce2fe243ad03d1f6519c63388ac1160e2bc4571967b0bf238145878ea108b221d437f8d0f13e22c9ca93959c9d4315ac56089e70c7a0d24a868b1b2a4245cc75089948a1320142844e058ce2415a3cac71b0fba268c74688aa8ce359ec3ca8d0d0ce22bac56e8abb0f1e18f458491731c622654566891918a2364426485c68ce31e4431e83491e0a34343388a07156e271c55a8ac5157a37243ee871b157e1b44b2246719e0a592c31e867115ea2bbc579871b1c0a49c2338c78f1e0a592c1a482532d021e4431e86d50ce25a363c78b1f20d341a458b46718692563433856818c7a2b9c570871b0fba268c62895b2ac970d2428bc6d10a2e094a2f9c3e70be5404e6df8f528a2f20341d6832912da19d40e685169e0b18f4332866710063c14809891ca7532af4b2d921ca027200c811901308661fc43a48b0d1afa2b3a809c017003600640118d7d2d0d3c16333866512175a244854ea19232314466085c698671e2c78287849217200400b801b003214244b74795acf618f43ca8a1b15ba276c5758abb0ad60cc46828b0b202622ac485893b1342265461996791d4244ac5844ea1a39e2c0a682c6650cce257c40184331a0a1fc23cad67b0c7a0d243ca8ea127522bd4577871b0fba26846388a291a1a)))) (q (q (ReplayFast.packedGroup 6 0x67caaf84f3012a10ec50847798f1a040c009863d239e161c3cc88c513e23c4c1a08eb30746197c3db85d50ef20254279899f164e126c348939f06e24a9caaf47798cbe1de2789c3a3182a0a5c91b964c93e35294a4b82530d12455455948c5a39e0cb408180130c7a1e341d68f890daa17ac0299199118a0c741438289044e0bec18182030dca1bb44f88f131f420f9c55890f31c0d3e8655d8ac5157e1c6c7034f138f7e26544c788b9182e1a245738a831562382e070835a93e32c2458f8aaf15023b44aa5838d1bad2316331865f11891de63ab87d31f41175e70587dc82071e34081877913e218f4769880d2022198c32f858700ce1b446b087b30f62175c789896f2b4610b419090791a5e1e2c24d82ff2b8e3d0ca254f13868a05e400b80d3281e06749784ed39626461cab14e1593be287c52b8b5a93e327c468687790f1a203480895770b0e1b443d9951f088610bc2168947283a18ec44d955893e334343c695771c7a1de4081891d0b0e019c3cc833d044a1a5414b8b68923b147438b484f808e010c2f247799a1a1e342c3879900ce3b4c70a83450ef2197c3319463123a10b47d0801b0f5e213a48ec78d1a1a161c0338ed31c2a1e641a287790cc6518c1d78d3102063c4c14b87af0bc23eec51c95a329aa247415089f0a8c71e34686858700ce3b4c70a8799068a1de4331865f067a0cb40819463083610b49e49541003643b44af838b0462008c77a8dd6a8c71e34686858700ce3b4c70a8799068a1de4331865f2716040c7898a11054202541ed84f30c1a2472508c7570036284442787a908c53c4e32f85870f320cf41a28e1500ce41e47d094c305422c9c48e89f1a46a47fa3bcc78d0b0e518cabb41039e961e344f883ad0b0e52c432f86632caa1de47c486d500ce17ac2eb85d500a649cc10f8f1312de0d140bc8017281e034c1fe8102aa8b2abc19795449e27568c21685872b463c4c18e849b050e4e2c03c82fb02e20f6aaa2caaf25a22a023bcc78d0b0e019c1d689f10f323e2436a8779068a17ac70a8053271649cc10f807902e23e84a94c42d05420f6a7d0c6630cbe568c9e48d672d0e008c250855d1dea3e82a58d4b10f1a0eb4abb89f10b0e31fc7c486d500ce17ac029951f085a112c1258286aa3f1e342c380671c7a4d9ca64811b28921794311804702e211fc31d851d0d25532604d809902ee024c30782a70a1e512aa58c78d0b0e019c4f88c7f0f3220341a295771c2a518e31d81710c46512427980429b730eb46dc49f1875a202468183ff015e40444d99587064627c23e5c8090f9602baa19c6d71719503eae683dc9da7161c75486f72986524476986230c42568c68c53a599c61a4a3bccc7d0dae2e3402985871d521bdc3cc94c329220d0c371824b0ef20a1a993c3a91829466636a83a72cc9461e4d38e4120ed3a263118e890c3943e6a5889a4a10f14fc31150698c5a26cc61e8bbe9bdf161c2ee8a390c35366e2ed8150923b37bcace86208fd74664a8a478d8f3614243f5878d100610c43f98d9b0cca24724f8c46b085e499a3c6c78d1ac21fac3cd85090f1a2bb47a58a8d15ea3854a9a92a5083629d41c8951e8f1b1fac3cd8509154627c43c68aec9baf375c3ef4b35966a1f024f8caed15ea34345798e1520d256a44f8841b151a0e2ca8f506995ea2bac577871b0f2e0d0c1a2897b09e6551437691ff1c0e05c4aa349f19c2a2bd4ad49087083610bc2169473277a2684278948718e21ef437689f12a51415e20d8cce9e834e943e54e6f865e37223f5c7eb1ac21fac1d1879b0a120cf41fc836b1f36088c7a58e6f1006549421894c9028e43e2737c7eb07461e6c284833d07f20dac7cd8223043639bc56f879b0a121fac7cd821b04460e8c19e83f906d639bc06a8d87122a305c58986492ac539be06a83f9067a3854a9780790e9e106c217842d033e370c9e496850c921f844358d869b8713c4a4386208fd71fac40686d11b851e363688f1d0dee594c40686d1065234bc3c647eb8fd639bc401879b0a1210c43f9863d28662c32737c7eb15be34343f58b130ad6531c32487dd1346268448c8c5118e232348c88b110f822aa46c3834b1b911fae686879b0a1239bc401843100de1fac6cd89e90fe6503cb42801b002e18f47a080229cdf1e6c2848e6f15ba273c52380d115422b845458ae728861c6c1c5832f1af6518c4d18429084e374c6e7935b2112566c3564e6f8f36142470a938b1a1a39bc4ed8a1b154e2c145858b0928760cbc6e485c528e635ec20d952f068a3bd4566954520172fe437691869cdf1e6c2848e15271641a4737952f12921e5c1968345264e2ac44f78a2f163225cc23684f32a8a1bb48ff8e6b0f7a05c434389951332188c48c8e410c7a36445b68d7d0cf2140c80c4e6fa0ae41a42b5879b0a12106c217842d264e2ac44f78a2f14ce2c6454d93c9065e0e2c118852106fe39bc4618995184e24a43de8f49184a2db43428687169d38568058e14a8c7375ca395327a0d21e6c284946308364c9caa4959d0a254c9e83494630836415c3cd85091c2a4e2ca97832d068a56d437695452b1a025c04a898d264d56d63248e6b26461a7c703558d8f361424aa29170a8c719242b59473197a268c4d089a7123231446388e41191a361c62d87bd153e2b4407180e10de22ff282bc79b0a12) (ReplayFast.packedGroup 6 0x31c462885c31fa90be62c08ec1137109c6401959d04e23bdc23e801b002e23f400c82f9008e497a23ec66519950be640182711dee5674a7d4271ab3a200c2c0879904e200741a182f9003219943f785431cb50be6401959d04e225642c087990686409c0fc833f003a11f49b784330fe20be46238e710f621a5434b93a92b4e16b40804c47a4de03ea4acd65b003219946d042718b021e64ace880312b2033c6238cef0cca48443f7862504e133be2c088032b3a25643cc80cf188e031450a936f002e10cc3f88cef05f239c43d890790b5a4ffa738c581052e16ec2dc92671ce1311eb2d80170cca311a4acd59d0b022564332809709da486c72d49598b021e64ace880312b2596c00d895f27a631fc4a253d3a6de4a1c00d927d12f60434196839104620e0c464890f2d0e4e4e82584ad0f1e35724acd59d26de25649e98cef875a200c2198cef063a1fcc23481991f992566ace936f10064f4c21980950fe61fc433082f9098e2564632849d20f125662c09055052e182c2dd85b524de1ebc9ed447dab3a4dbc401858127265a24b2a80192a82006c00b9687250e011c23e897b298a257c25687990da22562825c4ad04620e44086904b1ad125665f3834712b208c490d863d1d49531636594c4ab3b200c3339296a53b1d1494e559b8982547aac6cbb720f2089403b84a0a9ff52c4242951ea9af1d14375417b8c46186c0ca817a974309b45d086672435531639b933a974309b400988030862486c9548ba1145a1994a7c548580420064260874d1f89506647e80471f4f497c4b74f1f86860064a3b874d29fd185621b90ae88a31d2c25d86b884db004c136861508a2198c672c80d0d9635940014b9f9a5a006230ac01304da1b2c40684512a92547c33a85d517f509b6228861502ee0734672851329ae004c36384510c2a07340bb8ce50a262d140e081cb0cc6004c3cc83451f4e13cc535826d08fe1a5c349907923fe00bc1d6923508c21b745cf426da9221afc973848b075a126c7c4938b0c7617c4230819f04da053a672c4510c2a07340bb86630132004c78f901d0f2e339278fc09b0042130478f4ce580261b1c2288615002602640e68177203a52141a294910136551c2428a6b1c7a567230ac45100261854672858d0b1e161c7d386710ce9339622880130d8e5524a8f94190ce9185600986c708a2004caa494c512020bfc67287970c293396033801308a2552448094c505fe339497855498a8a152435c54a195de51642e354198baa4dce25e953aa5e319d49ea951ea03b40741ef524f85f20bd435d42ff85f60bfc35d500195ea2ac47a98a829ab7356c56c4f6d95ce400457a46fd85361bf43724f1f8686008400e8099085e1d54a0c4e3b82f238ec5bf4451a49e004c2288f1f0d8e004ca3181f51ed919c627886709e3f019c22846718e862eca228c451249e521c33887991e3e025a71dd6271c75493e2288013085e24047b8c6c700252eb62c6858f00892406a8f8901175a1aea3bad40f0ee919c62c7937288a3004c97886cb08a2161c685806729411146978867126ce004c36584510e72518c35c84bb0a72025c7b8880d0f16113c3d944518ce24d9c00986cb101a52841a18d2d003205dc1ec87b3075e114492754a1901a19c49b380130d965284022858d2a9238f4a64801b2ae70c8439d8c32808b011402386beaa93186c30e81772a3e121402354a1a6ce1e34aa4872f107a24cc502817128ce3102978c01329224d9c97885872942026c25f85dd0bca17ac08d54a180264bc42c3949126ce1b1c033957327aa1874ac69546a5e3004ca48936725e25284acd4b4189762d02a50c09d1c7a1b1ca3195c5123a1a5434981f50a320a9ca5055c58e863cc47fa84bb1409566e9788013292238f49b3959b2b3b2474ace55b58c6e4892acec6c70d2a1a4caa3847f0a325214023938b1f21566e97880132b1b524436395490e0247fcad48171246a1e5c36f8622a9231f2c9cbc809190d4bc697880130d8e518ca589490a5e3004c9cb858d16fe1b1c97854ab9a962a8a9cbcb7f0026186c9cb94ab090a1b1caa3539796fe004c981939707f6252402280470d8e1afaac3c809015d55de00d8019109d55ce3cc834327aa5332aacc719289955269b3878d240e4f4600d8019008e4f42aa3c6bf0d720c0c3aa53d1a7a2567aa7fc6bb048607eca7f933aa8331b0cacf81fb29fd1fae3159387136618b45a4829b0fd50f36aa3879728321c1427587d5079a187aaa3c79929fa2e8c38387d4aa3f1afc69386b8a5e313049788bb6a963150c29f86b8a9232dfc30d858d2c123db2a31c6bb0a8e1afa978d6090d7d3fe630f8ee70a1a3fe230cc2cd0c3138d619e92bd1c6a1c5a91bc2311bad33961a28ce4a39f08c438d8dd6a30f33443f04fa1804241e27afc6f729213c4e5bf829d05264e8404a4ed3a73e102c2758701251133be1d6957298530a6c8ff86e897d3014c1444a11918a1a4c288807893e30cbc67748c58d2e0b5c349478d8f1a05dc9b3851301251e3604c809b1215004e3c681030cc2486c009477988621fca21dc09b170a10e45f495a4820710ecb2a81030da235847af443b820610ec009863d1da510ee081843b2caa30a4368965288771e342c387990206004c331865f0c7a23144f883a31d660d043bc82972c9a47fc346840d06e2)) (q (ReplayFast.packedGroup 6 0x3b84ad3889b0b6e110c19484490bea0c9602a814e8297160407d861d04e224b40a581c52bf5052e40287fd0b0218743fa873d1dba57ec4dc85b502d602040a583249217186411e858101f6187430d8b7f02ee3fa4402843112161fd210cc2190d29242e39e94ee8c33033c2c080fb0c3628e430e88a1019e186406780fb0b02186c30e823d121657ecad28d52921710c45bf817102ee3fa44b783430032138c7b44319987a01e43ea82d50d2908f6067858101f6186c51c861d114203ec2c0861b013a3b8404c95fb0b0203ec30d809d1dc209c44968433062e18740678e3b02e23c4c4dc85b51422020436c814b028e0c7418c846127422e8c4b790e304792286adc8dee852703dc1b840fb81f6033c13882ad0cce199414987b58e7e20141908c328a6f2c0c5768acf2b6e2a4a07dc2710cc2033c33284c70c7a03ec99b86250c4e182c82a8b0f0a6e0f0c587858118e63acc9cf82231be625ba29bc0fb0c1a4cdc332853728ee3ed229bc0cf0cc2199426380fb0c164154333853681f709c433080cf161e03ec30cc48d25f5183e1d29306878f2a9c1f38b08864b1194450846881f703ec2c089b92abe1994192802109ee1e642888e4a864b26e433082710b0216d42fa80eb01f625bc192879881f7199407d8be3093a127c9ff92e102e201e44b7821928ee0f1a07dc9b90cc209c42c085b50bea03ac03386190b02019c3308271019e19942638437137216042da85f501d603ec04a42f98ffe409a149cec129f103ee2c0848b0c2e139ca25829323fa01e2067c0fb019e0be43308d391ece16045a3861d2c32071499d890085f31d0433086152bba2e1449940cf81f619842c080cf0e6e1b147a38d0b210e2402067c0fb0cc2160417c874b0e9a183c06793370c4e1ed49e988c516c216b42ef47b581f60be43a5874d0c1e19840678271266e1c642c0933b0d6241c42ee86110b5e3a7411196470d320e2437694e32915033e2c087990c361874ab893db019e57ec9ea936a8c1f16043cc866100ce0d1419e93d5109e179424e860f09ce006c08b95f105de1b245d342f98b021e6407d86611e8e0be43da86290c4a360c7d286c927ca08fc21a93bf0d711ed67a385810cc2186c30e92e92c320714499933b29610be63308e7881f70be44858d3905f203ec4858f670f6a1d042c08b472c32130499d86b892170be42c087990e8203ec332866713da242c51884c12b3e4cec06289b89a731d047b393372aa63e94596c43512650be617c8df11a7216043cc8e3f05f203ec7d293d30c36188c3149337019e3af4462809b093a526c5968edf0d7d4f4ea588ee10d264ea4508508781364f4a639cc732a352cb659680929c7f0be407d82710b021b1436487992676506c31486251b061d2c99b85810f3238fc37686992bce086474e80cf068d38fe587871929ed360e7d285810ff238fc76f8d831d7a421c361541ba67616043cc82f901f609c430d861d019e5864afd87f927b60c9404953db804207e4b1785110d314cee3458068a5d3160430d809d01323b84afd4e3f8136071474486230042121471f4fa5886642ba6a9d6190ff134e617c87ff1aa50be617c86650cce5214ae489d5900a3bda3fec7fd1a710be617c890b8cca199ca4295d1093a4f6a17cc2710cca199ca42863d01f60be4313890b28fa09c431e82f90c4e03ec36486650cce52142c08799121602541a089d515a62c5458d8ac122ea2ab24eacfe7130226246388e412a363e92485c49d161e0f0c3ce898118e21ef4a8d86ed2bce1a621e1cb171bc62b5217cc6650cce5214ae4874d0cca199ca4280fb04e216043cc83c309820be4acf43c38b020c9217cc0c5019e0be2192c01f093a24b41a340fb92160c9407d83c308622752898cb41003514dea3e8437283602521e1c6670cca521407d83c301f654fc4028c7681f70c942c085370c2a019c3648799068a03ec99b86251cf21d2c4b78ba78b021e6419e8067093a006c21c81770556512c166869881f716043cc833d068a1854a68861b0c3a26e42da9131174605dc0b883d101f6006c27b89330296051c03b925b08c11ad61a190248a6f16043328667290a1e641a285370c333b044b745378b021e6419e834504e20c9436486670cca52143a68437012a14dc24e89b90b6a17d40a580f5028e0c6411286990c322c3a18cc3fb0632118230cc6ed0c32185c2738ba72895186619e8fe7130e3a3c2c0848b0c421ad41ea83070612186278fd2e90b6918665678d73161914de99b86250c1a523a192c581064a114624e80672bb61e62192c5811e3e1854b0287370ff210e499d8451064a52c430d4325a676160499b8067012e05e431185370a7e1b0412283250f0e0b6430c56059e3e57c62c080670d2623143cc93092742576e1a280449d5707747554f1f8cca199c78f95d18cce199413888c50d2e4f6ca8f95e7044a3b045da95cd84824f92ae4cec128f957165878a059bc62b3a485c5810f321d04033806f068a39c45028ec112154f6e33286672b354f4e3fc81c51d12188c24286b8a4df200481f4bab8e6e2eaa177c58105dd3b06332866700352436486806f21da39c633287472bb9243604d890c9b4338ac7ea4cef803e00841a38fa2988f03ac2dc4b238bda160496680f70752576c2f683a9164601a43db495984620e443de85c3932a) (q (ReplayFast.packedGroup 6 0x3c1493c4119847a03ec067827102321cc41568401098a158c37b8f1d228e4d7c3e986950dca53746258eb713e9158e2c0809b0c3218a499b8625107a42e42b18787058e0b441678b531be6024a30cd3030c361874275816b107a556a262c0fb02321cc40678271055a100437b8f1d1a5e1a54372878713ea0c7c4c64401847a186217cc22320e9046611e80fb019e1604485811905f202b42008bf7098a026c4cf87fd266d131607d823d019e16045fb941d1b822d1c63789e90c5216bc75e8441088e0daa200c11901f608f417c80cf1216131420084c70b0226b4a144401815a4ef4b4380170032257c00d84ad004615743ce89871a2e133c24695fb118a4cda17cc11901f608f49cc840100ee0cf4218952e8233242c11e80fb019e160448680ad05f2197449a87190e8e50743ce8981130e31c4747811912f5267e981861d0986070c605411981f61d1c067823d015a252c08c497b95aa2c5c2ae87630dda0466349869512ce335c24e81f90232024a49ac65d019e243411e8bf7121603ec2c08f47086a50745a386290b5a52e232ec90d05f2033c11e80ad12161f6426289b10e3227044cf879d1302261c63889ed0cba2a7c55983e712f519763ce89871a2e260463881a50e3202b42fc8a310f3a261c68b95bf130231c4ac1879d130231c48ca89891c82261c68b8e8f102e15748c68cf70ec6466c377893516b221ec747855d0ec61bb49868695095a12ac1018aa30cba2f24340839b03b128c655b8abf095a157496a84ce93db2b545798b17095a1574986499f819e08f448682f9015a267a4e0c719015a257cb4380170032006c9de8023095a1e742ae930d130d26c648684c505f2033c11e80ad12161e744c08c71241248746b390ed2c3e25ee9bf897b24c1131611e80fb019e16045a384f102f6189426285671ee9267e5538abb16120f1c930838f1c6625ee1018e36921b242c11e80fb019e16049cc870708620fec3c69367129239c4486895f00365a1c1c78e79283a24bc4bd88e10f421c64256898712fe3a545c88c810c8e3c843568b951e711c1e313870729b525863258920925b03ec3a484331e8d242e11e80fb0f6b1d24b1f43c38b02189cb15849f2c3a59ba11ec665019e09c411e8eef07862c5415687b4878709c411e8ad30aba033c58380fb1dde01bc560866115e212b416e82551636297c51389e70c7a16041e184cf22ea1234556892d266e182c4b09216878723dc47a8d1718e2320474a893f2336173c38e89b10d010c6e342967e847b03ec1388661019e199c332863d047a1cc415688050f6a30cc76080172d0e00644af93bd065224bc470814b091a58a212ac7ff205108f633080cf0cce199431e89c10f3a261c4bf8d1717223204adf823d1d82005cb438019277a3c9c4708023095a3c6c6a3828f063508f63ce8255130231c431e80fb05f20f0c11e890b266e182c3de89618dda3f7a485c66101f601bc3a482710cce19942c0892d093a242cab38961068203c42db85f51da650e2485c51b23fe1a4407c94b51e0a52f211ec63d0cc209c44e080fb05f20f0c3a482550f3a260463880cf0b0208f449693370c161ef414a86ed0dcd08f63ce89891c82123411e8bf915dd095633089c10f3a2624720897f1902261c5c8898118e2199c332863d01f627b417c82551d82487400b968700324ef48768d672102465449788e1006e008c78d8d47051e28c4793425581f627b417c863d0f3a260463883c304aa2a7c7188ab284ab18f433089c101f627b417c82dd019e1d2448595f904a9242e3ce89871a2e56fc1e18ba7131239044c088cf18e2123411e89d314262bbc5519081232a15748c68681099e2d642558b390356069ca3042558c7a198413880cf01f627b43ce82f907862e9c4c08c710e9219942638667133e0954551890b26fd095607d80cf0cc21994263899f0c7a09c44e089ed0f3a261c68b95bf05f20b741e18ba7131239044bf8c8117223a3c4c08c710e92199c5ec84ad1a8e1e3c355825512171bb4ab3890a84ab4dfc3df9081232a2aac1f4855d1ae6135412a8b56974f1e744c48e4117472fe455f4a318aba1c743c785770d0230940d4967693db199c332863d00de3b0400b9687003243b41c78e5100452706067863d159a378c582490b812a160478f89b886371c74ae1423d8f3a261c68b95bf17b2052e3ce897f1902261c5c88d17095a3c6c1478d47099e3a5405e81110f1e14a498d40fb84e22c3c07d80cf02964cdc11e831b17ee02b43fec5ad118910ee1918df4863709c40a58627047a189499b862901f6033c2c084310c323d1c9b3843b0e32019c427849d2bee2314a0e86d90f3a087c4c39631063508f63fe814b0c4e08f406780fb015a4cdc5888e670dda22861118694913715346c947fd8296189ca8e823d84e2052c3138625266e03ec067843107f6186411e8e35067a53941eb85b305924dec36c869a847b09c406780fb02964cdc30c862708624d9c11e46198862112640287f2847b0fec1da8aa9047a231424e89c112dd08f61c787a1131239044bf8b4b065e1b64191823d207658b434183ab1ee508f61c787a1130e345cadf89891c8225fc6408b911606287c5768acf161a440caf9414b81f6033c2c0861b0c3a28e445080cf04e21864156823d0b0203ec30e861b12162014a06814b21b6) (ReplayFast.packedGroup 6 0x18747fc861f1dce1e5c99d8511203a25be52883de92c35434588490d82ee10e41ec47b58ffe1de239fc2c9054d12c611083a506d110de25884368ccb00fc01d8d991425185e4908b55021e488a21bc64721bd03262498b5a80df033c4d682ad00de10cc3fc8749161d01be15687b5055a0c5c58680cf00de10dc1568fa5157a185c576963f013a1c642c38adf16061e744c08987184e31c47478b912342199405980c91816128c58886ad0d4e2fd48cd803d0d0a34ea332c2ad013a01bc30b8aed1f4a0264b1f87190f3a161c72d8ee1055a02b468394e2886f0ab4332889700de10dc15692950c2b1ffc85a44378c2e2bb2037c61700de10dc30a873f1e8e2bb230ac06f161a25bc21b80cf0c2e01bc30a8aed1e8e1c642c38adf0f3a26044c3897f184e31c47478b91169646845c18aa90ef73d8c5888a1f13be0e3c1978b6d0ef61a147a487bd184a2d3a3bdc9df0d4e1aa42518c0b020a243456783810a6206e46884615855a18540378b028c2f033c2df8b990c2e14240378b0e8c2f0ab418b80cf055a25d45cc861712c202b44d88d1f0ef5306e75089808ef715ac2df82dd162e298c4f58a2b0f3a261c4bf8e8f19022e9c4f686471672306c3bd4d3987260e3c1ca8a99155e183c5404c1b8c8e1a143438815021e306c4e8869f0ccd347e7508d1e93632c247508981286125865728ab5062e2b745078a47139e0b74570879d130231c48cd89b10c8e258230bc2ad086e185c39f87f88c2f25d4037861705ba1e744c08c2718e22c4458687bd0f82242c37786f1241e192c3238e1497b32ee410f8078974f192c9344b99855a3e924bac2ad0866393a4b7c2ad086e393a333c64b104a23acb3893208ccb1cfc5cc4617819e01bc56f42ad819e199433386171d8223f400b8019008e0ab47d380128cc31b1ca8f42ad8cce199430b8ec10cc24ef431e8eef12ea257c06796850032005c4708037174e008c15688050f3a262472086790a9a25bc39891ea974f15ac3ce8de31302261c4bf898919f6309c5c88c811c8231ec07d8d87216e437c6ce91170cfa0444258818914ba08d480c49758c2e25d25a8c8fd1463497ca7d49759d82199c3328935802e0064a0c4617819e185c009893512ea200c51649c18d9e4a724bac0cf00261d24332866106020bf492f8e970dd5185e49a806f0cc2033c30b8509112e10cc3a482dd0c7a270455b8af3146225d45774a31866e284c4e9879d130226246568c71119e390478b87bd231a19e433e86ed1fb21b9420f81a705160f124e0c9c1126a01bc33080cf0c2e142444b863d05ba27b43ce890b8ad626044bf8989195a309c6408e411e2e361c86f90b7232219e433e8525121527b65318b0913d62b0c19b879d0a2f15ac4c0897f1252320434390df0a2e42da4e0c93500de198406786170a12225c16e863d139e291c5078ad915ba2b9455a89c113622b824e0c0cf126a01bc44b8ae50c2e198428484330e9218f44bac80506420ab43c2878b0dda15344ba879c93630cdc3ce898112fe26246568c71169632047208f17231a466c4d884b11242044420f85cb2baa0e1a30bc935112e275430b8b151636033c571866115e215ac51382dd0c7a2704491893b216e367433c867d0222155452e8f17031240524e0c06f0cc21d243328c710f7a1bb4372958105f64f04260925e8c2f2754330863d0c2e2bbc6f18ac88c2f1e744f6856b126a275444b874900de0b7433386650c7a26044c3897f1312309c63888171d1e32146408e41191a437c85b919109463f1492f957b28ce089c17d86e50dd61bb427986172b3e28c43de90b7020a15ac58b8a991b3a04445408b5113822aba5a8c56b232259e480d8fd921761a048638a5c9463323455f8ac30efa2a1c3df86790222483c9ae8fd893db24d44ea80cf112e01bc31e8ae115ca2ad43ce898112fe26246568c71169632047208f17231a033c0378ab50cc22b644e787490cce199431e83371362128c7e2925f2af6519c11382fb15161b9437583930dda13cc30b8d5b07064924acf81051542270607495649363173c7ea8bfc88071bfc201966e926b033c49a89ad8026200c77b4935961e198449a8aec92f7118c234938b273e0b640cc841892eb26044c48c711c821efc34083e120fd24d649a82dd0c7a1ff450f8b030f3a26044bf8989184e32047208d87216e437c33e8125096206a49f4493593aa24b631e890dab8a2c32485c1a9024a29723fec0cf15bd1f165688f03294118de31b8ae087870f0c311470795e62a04557839b2a9d197604d84f11cb5158e540924914dd140e5848aa724922aea200c38f1ce503160629024878f087c14043c38a7e1214744427184361a6211ecb1715560f9c55f4175878e2aea08cc1d51fb103ee2818678819f09c408c87c504e204642b18ac1019e08f405680fb0b020f0c0ba8629266e189c8ff8b1b0d2a080c111821f155a2d4454b4175a606186c30e84eb02d605d403c91ff043225d21e1c0fb0b020f0c5a387472aa64cda1e1c0fb04e204645698b150aba033c5839141125a2bc426384ad135a0f0c314933723fe56021e1c0cf047a158c05680fb04e204648a087490fa60f0c58d8ac115a6160430e95fb1d6e123420086ed099e2ab471c937e8ac7046411e80fb04e24e640378e710e0e131643a914088033adc8ff869102de))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c4a271c01b26a9131636491e0878729bc4f88a9c855b087c5dc41578436470a067c1dd2bfd01be06782ad02ae004c76a81572b3a01ba0e4c485098101be0e48157019e004c03782ad199653ea0e4c80302af055c2c382ad019e138c276806f039213142b191410a120f0c6054615871a2cd22b1c587019e026c3a384f118de2d1c32e816f0c761dcc37145098392131403791410a1213b42718157055a158a284c4ed0392055c1568f67097e58da271c89709d913160e4806f055a138c2768887098913b60e48b0e89c7072403782ad0cca2c3a154c70d0f0d072615681c902ae185497582a90b0e033c2718c6f168e19740b787b489c70aa415681570392185497587ef0e7a02b4338907109da138c2c385dd18163d1c22584470a12050408a813d2b2e4b1499c8b111fce1d4eb0789808e7b055c15685870ce2302c082861503924bac7a3841b00de4fd475993f715523f9c4bf8b4b1ab119c630a82a9055a055c0e492eb0fde20147a3844b089a111c04d858700de14fc25f95850a12396c3118b61003a50dc125814f00aa307ca8e461583920ab444381c902ae10c47a3873d161a055c2c381c9055210c47a3873d019e474c56f8b830f3a26046388b03155225fc5a5898717223a3c613871923421dea23ec6c50d710aa644b82a90392055c1568b9b0ce21852224c33d06d50aa60e487ff08f907261568157039201bc2c383b7089221d415485638ac61422333c48d0b41183e5848e31154d158e43a8587019e045c605899f2432130a284c0cf0bee2fda224c89703910aa6156806f02ae07242c38961076d07260ab82ad00de161c1db81c91e8e1fcc22481570b0e0ab4067806f076e0aa462683c3a8d21772154c2a9055a055c0378587076e072428484bd27f254720e4c587039207141e18c0a8a130ab472743b7802e55da154c1570b0e01bc1568e3b076e3d1c3f986710552112640287528553055c156806f0b0e38ec1db8f47019e0aa40bb8e890c3a008471e94c8876f10e4a3b801b109d0aa67128bb51815055e15680cf0892183c15485091ece1d043f7841b076e026c2788f7b2aa61bac3768a3d23ea07fc35d801d0bde225c58d86c9088e113409080550f7a534c0ab9500876f112430782ad019e0aa4284806f12e90aa61548449055a01bc307874713d2106c3f7890d076e02b4223844b0ac62bcc55b8aeb066e51fc2228a8d0ffa2a8a2b1c2ad0892183c48682a90e8e01bc3f789e90896111c1db80ad083613c406795531f1e1bac37689f5147a47d414092bb1fca1e842818697130225fc2468c2716963644b1243b7855a1124307890d055213c43a3809b019e01bc7b38f7b08fa37c420d95530dd61bb43b98447088211344fa8a3d23ea01e435d86c327ca00740ff910b094617bc02a812129a61e840ab8e8d1302261c4bf8c711a2e2d2c9f08a2916f6158c53642a98892033c486860f00de0ab44ba80ad0552199c4e98a4b14262bcc55b93bd15d610d419b84451c422a8c577879d130225fc6138c7116961f043de919b0dda1a4c8f08695091a2a34b1182030b2e08c41db878f109a425a333c0cf0892183c4868667055a01bc4ba82a912ea02b468f4667855a01bc4ba80cf0552359c6c68e21055a02b44d6879d12fe320421b8b4b130e2e44561833713d6298c3fc87191e42199ca3f941515320e3c69c8aaf0f2e4784a2294288ccf2c5c3ce898717223c844bf8c81086e3a3c5618a2b14c610745d4866713d926b668f8b088553273c5238a0f15b22b9455a968515ba069421a8e2115c21e744c0898712fe31c45c88b4b1902466c30b871d0551185e19b8f631e4235ac30b8b5504721074087838692eb3d9c3a08b2c92df07ec1224961886a3d9a486c8970891183e224806f055a033c3078665121a1312332c665228210e41e6460f889201bc15680cf0ce2183ca93890d8e8e13c45d994872912188c71e817116e201e2443c7471cf1183e218860e8f6b2dc431d460f8ce20ab49b384490f1a033c037860f22e627a43fc96850036006438c873111c200dc011879d264226044c3848d184e2e446c38f211ec603543da90d921da56a41fc836b0e024c623dac38f135919963a386650fdd0f363f583cc8ccb13c45d994870cc919c615687b48ccb5224a7e87c705361b9a307cf670e8210e43f7893309e219c4aa9902288932c3c576860f055a1124056950d019e19923fecc1f2576092a332cadf1a3e2c42224caed055a10c4332844916191996067950d0c1e0ab456f8b1108624d9c037866507f20cf45a283d702e244d410d8223054d19963ce856b130225fc4c48c2718e232047208bf51b0e2c0c5548f49184a1ef4332954301b60e3c19786ef1666358c41f460f855a37c45868aed2a1a0ab46f887fd12c224346398887055a033c1c98395152629ec3648e8312de183a443c56b0d3a1e846d4898112fe26240148c2718e23a845a58c811c8236443de87c10d921994aa18abd0dde1bc41f58a932b8a2b3c19b8b5900ca191c247933f110e500c91f496fa3c24f4c3cb93a90a3648c2486c7fd055a54340378e790e9625bc1fc833d121a53ea4b7caed055a10c49b38df100de033c55494fb071e05dc3d08975130238f448e8c27299225bc6c849b1871e2aaa4d6c7a11302309c8ac89891c82434cb3e8d9092df12341a1896e92eb) (ReplayFast.packedGroup 6 0x43b4943832f1bb527ce518895e9283250435649dda182194c81749358ae6194c73f4761ad0e1d849de8019002e006c4ee8023126a257c4f9894f279127ce00c801700362774011893512be15743b093bd00de408431f8dc7240925168aa8d7a926b24d49e48761277a19244a24935803624d24a2c0190036005c4ee80231dea1f7400c8017003627748aa80228ec3006400b801b008e19848128019002e006c3b086d512891d8661f80190036005c7ef8979002640842b6895f0bd64a1cb4389dd004624bc470803700960e4411889f312ee2374876832f01c247c461689e5122a246c1038bc51696321468b837f04c245dc3b049f392be08c461f85eb250e0e44b43804b0032006c00b8fdf12f2004c81089dd004623847858bf913e624f449d889918e21d7e130875f0f793c2e00d8c3f0032005c7ef897913ba257c01196870aba004c8109071279217ac94383910462012c81287a92046011c712863d263a1de42f2841b12861e5c5328fe121da231c7858c85261527ce2ae8ecf0de21bbc025856d17f224f449d8919173a373c48992590b2e4b2c84491b70bfa061406c848f13e541c677a8488a04b408c00c801b002e3f7c4bc89dd0046409400990210ada401c6b3930f1b4e4f2477a9340a05724648f85025802e4f42811cc3f0f5e005c00c801b1fbe0eb41d1958c987f006c00b80191f76161c8108fdf12f2011c71285e3187e18f44ee8023100640445ea928721da47c4613893b17f25a1a61fc01b002e00647dd8587008e389433985e293bb006400d8017008223f44068c3f0da22f9c4ee93bd208656324eed68713ba1b445f390ed298a257c47e801b0032005c0208c3f2a8220347fc9659250d277636888fd0036006400b8041187e27745f390ec987f1b5c61f49dd86924f2400c801b13ba1b44ac650158d9622127fcc23107160cbc08693931fd336fc9ad49ddad0e20348199287002e006400d8fdf277a5504023864913ba257c365888529f53f7e2f3857f1f753f1621883d88bff262472086790cfa2604489902b1672156c6518903201e13742ff4fb580e60a6c97b4f9590163e527d3cb4502fa01d427a86f70dc53e968408f17222935de2dc85191de12e566bb82889353043c5ca86ad0d561c7c4d44043822e04545cf80428bb7176c0e5951e9f1f5524a8f81cb0bc13dd606f859a9dbb202476e4f739fea4a8435f4f698a320dbc7cb85b30c693d5606a80f71e8f166c5734609805e06843044f3b805e068434c86098a32120430480789e73160c24e85bb005e1a6278fc80d0bda0ebc36887b89e27282495b4f05949e01bc5334eef98e2309c2b687c10f7a165c161818d0a0e459a443c57f142a3acc3cc8b831f7612743bd88869dcf179c2c392ab0b6e354c70792df0cc63a12688cd111f5d253e38d91cb129d3b762bf85ed13da2c8c9f392cd0a3218e276bcff5097a1b1c3a881f504ce563276acadf20862bb2769c0730c713b061f085d69d6f2c7c3218afe9d3b190c57c4e97a2a61b8a67eccfd12453a562c6858f008a08fc8274e73973a41b2738c4a3265939b63248ccf17d6437a71cc65321bd2f865f0806f16e338e45b88ad89c9f3f84a8c83849c9728945744e3fa0862eda71dc7bd163d38e65b88f3a9c6f29bc55b8a8728a23b5a71ac6cb17cd383e6a98cd701364b7a6facb1f1da21f726f9c533057912ae11884ab0e3a1ab26f8c7bd0f8214040c393429b33179c65a4d938c862fe26c1d3870d6a0f626b1c64315ed356eaba807897472e8c5594d538bce15fc8dd8bba818315fc2dc93d90182007c5dd94a30bc1311e2f68585188d34ee2518e0e9a7348145804d1f961608c41c5832f14ce28bc3de8ecf132a374c8f28d1b961608c49ad4d1191ea32049024c7383ea413a35ac3450d691d8608481070ec2135459ec4a709562cf23b0c7610aa61aa4b1d884a98df0cbc1c4824d0692299c5178a8307661eb4a5283b515ae157463784a3095a2bd4742857f0bc2072c698879898df012c11884d511ea2f145a593050d5a0dfc0848f60983f1d8c35385550aba11bc2594c138d9e1eca436cac5156e2a744368a6e89ef52c427b4c0b839619ba5fbc797091519be337806f0ce92ed63e7851d0c692e6e33485dc973301bc0464b938b362dc62b6856b15d12d86120831d050d2d6e13286be969f1e7458d4b4795f63f445774b3380de19bc3fa4b2d87360cd468d49738b0616144b94a5194422a0c56b8593074635847eb8b190f2e4eac24e8c1314322c042f38bcd0ae63f8c7364a2987463f5a510ce1300aa27b607c83a90bda4cd40ac49e995ea3f8c6be49ad8ada2c024cfc40f10121f3a4bac3b10049258619e836b257e03e416b8078921b1bfcb35890d0a8e1ac43ab8a392b21243637186e5090a28e4a6186c90d3207dc4c693d50b164fe244bc1ff14421b9428886ea910f1e5c88447e980de2ae20fec1fd0f2e518c35d87450db629ac00c47e78fce1fa40e74875a77a257c27190212d0e15cc31f8d47095a157498689268ffb01bc37581ff1f7a47d404e809917251ed62ee85e10cd219ac06580431c4a1d24510477ba3fe1a64111821b2512143c03c47738c4e190c55c473d9eaa4f02338c06f011a4cec95580128bab01bc32f85d52a8d19965f08ba715e919760d590848ac71e7c9f589888a1310a492244ed80de)) (q (ReplayFast.packedGroup 6 0x33ec246845512ee53ec37f84af0d3213d4296c077044912be37f916488ab1d848a080412a82006400d8017050625e43ce897f169626044898c71184e01bc810856d125e238401b92590f821ef467d818d0586141c5ac845512860e4c1188fe10772500cafe852d0c01115600c801b002e0a0c4bc806f20421d848a080412a821e744c08c710f82309c92c818d0f7a0b0c470892f0ada33ec283884312b620ec69e8871107e23a44c38b9112260ed464f8471092a1bcc25584dc850701bc81087d90d3a0104aa087612282006c00c8017125e238401b82831ace1e744bf8c810fd60ed422a880500461af49008fd10ae6194402781110c7e12bc38f85fe8fd7006c00b801912861d848a0879d131239044bf8b4b130231c403790210d3a0104aa0892f11c200dc1c982311fc2107c20e87eb277a085ca0e96870c7a1f041f4929a8fd70e4c4bf8b4b04623f8420e841f066e320432892f9140111563b091410f3a25fc5a58987172201bc81080412a821a7400d8019002e24bc4708037072608c4a7d845500461af42b9804f0e321c7c3f8841b28fe0e143c883390676581c1bd46bd8ec245043ce89891c824ef410b941d25ea5a1a027c97f169608c41c9898717221aa43c8838306fe06d434286ad211232046428ba9021a043c5b28b55009e45da22ac06f0082006c00c80170dee1cc44c586fd0d3208942188fa685070954a7d4257984e433a0ddc7611a26450204fd3bd050624da020c761228206ec9e480170036006404f879d12fe305c1cf804104ae250c5a184210e32315474494fb126e24cca7082972cc9095e7a5809f8ec24504876838f0036005c00c90ed187e027c49b82570ec245043d0897f182e06ec9e487dd03764f2431e8649277a0a0e2c383b684af53ec3b0914103764f243d0897f16960cbc79a801b002e006461f8981126e2c8440b8cad008e24bc02088e1006e23f412b87db08aa138c19486bd1a1e257c0468d670e4a0a0c490820306aa0fb48c7968688ab06ec9e480190036005c77a42578ec245043d0897f16962dec9de8587182e1f8431e83b6817b0f1479182b50521027e876876122821e8419780170032006c4c088170082389447e9287013e0eac1f0835506ae080c06a827f08aa053a04fc0190036005c04f89770fd64a1c1d590ed187e24dc3b0914103764f243d0897f182e010447e80bd04ae2d0c4a183d71afe26cc86882a684af06ec9e48019002e006c94383ab04ae02f63b0914103764f243d0897f182e37fc20d81bb27920cbc3b091410f4225fc5a5837f0702305c4c0801b0032005c49780370fbe333c65487191ffe24cc05e895f0d4224a204fd2870ec245040dd93c90f4225fc5a58c17130243b400c801b002e011c49780371c4a027c20d87df199e1f846548719277a18f432785e312660cbc1bf8fff0bd2257c35089c512f1027e0dd93c90ec245043d0897f1696305c4c088cf102e43b400d8019002e24bc01b832f194a24b44a1961f19662d0c2108cff06ae02dc04f492d8fd64a1c1d5801b0032005c02088fd07ae24b41538d7f86460b2413f4cb38036006400b89432c3e3c8a496c0190036005c3f590ed187e24dc0dd93c92a5e13ec27587612282006c00c8017065e1e844bf8c17169632944c08c711e922624720892f11c200dc70187c10dda0fb437191150e323b923f5c0170032006c8768c3f126e1d848a081bb27921e844bf8b4b182e26046388797065a3c2c1a3892d02e21fac7a48e89194a109c65983b7277a19246bd890b0e323bd44bc84e31afe53ea3f5c01b0032005c4bb94fb0fd6577a785c1bb2792106c744c7970036006400b8ccf0fc24ef431e884e925b0cb43cb80170032006c8768c3f126e1d848a081bb27921e844c48e4112fe2d2c60b898118e200dc1a3892d1ace3d246528cb3076e4ef43248ccf010619f42138a5c99672624720897f182e006400d8017006e18f43ee87e105e2371a496c3db0f2e343c744892d0fd632cc3ea4e898f2e0f347444c3f8ec245040dd93c90f4225fc5a58c170036006400b80370c8631543ee841b05e20cbc6528fb3128630fc94383ab1e1625dc1ff825784ae3bd40114f0b8c862624720897f182e26046388f491b8f020c52e867c987f0cbc3b091410f4225fc60b8b4b194a315432187dd05e21c644c48e411302309c00c801b002e24bc470803723e234144bc893312be5a1c8e08e0121022484271883b18f2359c518c3ed18e927ce2b68c2c83771d848a0879d11fa006400d8017008e27ccb43897f1902260440b8c2700de40843b091410032006c00b80470082389490293bd187e4a1c63083ab12f215b42cd859701aa12340a781df0376371c1db863d1bc6138c19486d31461371e3b091411b8e43b4197838f1e160d5410186990dda30f49238d669e17006c00c801707c23c2cb0f89770ffe30f43e74f0b8f2e3f126e3c7971b8d30fe4bf8c8100de408490293bd1302309c3b0801b0032005c0918c3f12f217dc8f8856d1f76166c876879701aa371e1109594987f25fc640806f204248149de89891c82006c00c80170afe0edc31e8c3f17f2008a61fc97f190201bc8109205277a15fc1db863d065253ec40289891c82260463887312052359c3de86790dda41ea35ec6cd0d7928c600d8019002e010447e828705060e241cf83ab0406) (q (ReplayFast.packedGroup 6 0x16744a986370ed130fe19f834128f12fae36789379012319204ac573126d011602280970a363a0a049c0930129025e1cf8fd7273e356a022c6c906820cfc9c08044812b025c04a8014975f2c7453f8afd15822bc432985731ed63eca5d4c6db0d71142e2858b1d0f3a1be4376898118e238ea5cace671639142e36683290a161cbc3c390530d71142e39786fb0f0e142c3714b7582d618823dcc3af0bd61ee25b9c6d70bda014c5ca828696cb1b2cb2c4b5197c22bd47b68b732d1529a639d87390029271639c88051d5a4d8c2a094af27222eba4c5cb1b0bae2c72163c2c70655260eaaf91d90c4125e63218dff12ef0bc494d495f98a641624adc56d1cbd250e8068beb218124de3298c97201924ce51e86ea925f01bc49786e50dc647d403b9152925f01bc380870322a647d4375492d8cd619a404648fd8c3629ac97848e1a66e57b246ec03b007a4d6a178c7dd05e21f8246bc6cf0015213e36a8da68d7b10c43e544e38dfe1f343498519197110261d18c30879b146c2da43b790120a0a1c2c5b50b6e146c3a7437b9c3e2baa19dcc1711c6260a141c33d080a1f3c3e88bed187a1c540ca8f97043639120ddd04f090e1afa01bc7fb0746267c2079353006e103c4cf83a3008f30f4020c68d21fd00de01b84650fe6066c7e64037886a10cc933846b05a60caa00dc8032cb6370400cd2990ec1005e20a87ce802b00549e480190036005c023808d16a2257a00ad4fb00821d848a0837b1ace1e744bf8c17130231c4046895f0036006400b892f11c200dc14181bb0fba18f40dc8933084e1cbc0118c2506764ef41db801516723d248cb8b5886771d848a0879d050635c2020c76122821e744bf8c17011a257c1c2837b1ace1d848a0879d12fe305c19d87190fba18f400b90ed0032006c20d8429084e0f341fc90d9076a261c747898118e202344af80412a8224bc470803729f61cbc5a283d700460a6c8928799002a2ce446b840907e22d6437787be88131d848a0879d130231c4613801b0032005c0c0817d2732161c4bc84092779005600d8019002e196432a801527790f3600d8019002e250c210876122821e744bf8c17011a257c1c2c7df0e3224ca1bdc0412a821d848a0801b0032005c46e90ed209a25fc60b828306f62d0c4a1437b802e006c00c88dd21da0104aa08761228253ec141904d12fe305c3ef87dd083618f43b09141079a0dea19dc01700360064046895f008e567a141c0190036005c046895f11fa011c935409f81f6165a046c76122820104aa0801700360064046897711ba43b41cc87a312fe305c14193c90676027c3ee433ba9f6006400d8017011a25dc19d894307fe0a0c9e4871b1f2a138a04fc63d05064f243b091410036006400b8e870c92027a1bdce8720410cee020801700360064046897711ba43b4141800b279108161c982310141023619d80190036005c04689790ec24504020954105064f243ce897f1696305c4c38b911302309c4708037040a1f841c9823128fe0e1422a879116ea24b41bd420585064f243b09141008255043ce897f182e213c3ee87270032006c00b808d12f224bc4708393040a32ec1bc8516840b1d848a0828327920104aa0879d12fe305c4278cdd0fba1c9c00d8019002e24bc01b8429167208c41c98e0106762f7c430808d12f22d2c4c38b91190a260447086bd0d56271449b879321ea15bc1c184b30226012c9db8261040a0c4a49bc76122820104aa0879d1302006400d801712f208c44c38b910d56309c470803712522dd4496c46f0b2d1af64bc88e1006e1e3c3c886870d79213e19d80190036005c04689790ec24504020954105064f243ce897f1696261c5c888e1006e1f6c8448393046211546ec87910d7b1a141c1918310310cee3b091410f3a25fc60b898717220cec14193c90082550400d8019002e24bc01b8231084e10a43f5884a86770a0c9e4801b0032005c497803703761f8465487270c9e212a046c76122820104aa0828327921e744bf8b4b182e261c5c8801b0032005c49788e1006e0e4c11887eb011a1e44197833706760ce46ec90ed12861c9c67392870d7a2064425842902120e1235ec08d0ec24504020954104621e744c38b910f221aac2539686811b1d848a080412a820a0c9e4879d130e2e444bf8c1704621fac1c9808d1696260400d8019002e24bc4708037125251fc65286870d0a109c2ff884b0d7a20623f5ccdd0e4a14c435646bda77a0104aa0876122821e7400d8017003225fc5a5823107260e0c0238e25020e318494345ff994a478c8a4884a8b331e441998335103229a442587270d5111563c9878f1bb21f6ca3f408d8f1e1d848a080412a820a0c9e4879d12fe305c4c38b910036006400b892f11c202349de91490aee15d422a865b0b82166222ac01b0032005c1418761011a4ef48a093c911c224bc02095410f3a261c5c8878f12fe305c8a485770aea1f84b4384ad1e361aac0da8a68811b1d848a0828327920104aa0879d12fe305ca7d8569131239046578cad0d3a006400d8017008e24bc47080371c4a31844279687250e18f4339804b073a1f7470087e1011a1c6439384e3083644f47d282af0fa61bdc03c86e50f321a54ad782a50792329c11242838036006400b845512ee237400c801b002e0a0c4bc806f204215b402087612282) (ReplayFast.packedGroup 6 0x4bee3218adaa5f32bdc2b68adca5e32b2c2b68ac6a5d72a3c2b68a8aa5d301dc039863529014b863c9878f0ae62b2c5478a7720962bda968caf50ae62c0295fd57d15cd4ade1c58a92a55315b456f52a1957a2a4c6df8a7a81a7034c04943c387862ad294cc43508cd26b60ca923507b207fc1534947958a0cc45584807935a2b9a192c3250be1113e40386d10e12251c3d9844f0f9d251e38486d1100e1f344a38924a50f0c0c17a8784a4f7200c9b04ccd9dee3334935d26b20fd49e63f9926b886a00527d4c78708ae1e0a7b4c51d005e3ea25b5c79d16d632aa0f6c687125207b435544038dfe43c42018f68a4d3105c03986ff21a243c47cb91cb867e472a87fc3a521fd45c61c89236823319f408c8678976b2ed43e84ff795463fdc324806f156136fe08683911b3a36fc82c5001a00245c290ec3af200d2ebe251921c8eab18fc6be417b8746369c136932700a648fc5128221098a3a0c5b08baf176e1d44a61958f02f61d52020c04123fd491625e93f8a47f0084b0052318c8641ca90ec7191fe9362636a8d88a4330cfc909c34101253da67b487d4800f0a0c37f91d717da001c0d0877aa41f03b404952098e2a22828fec0fd06d547d63fd91eb8fe61fc4ad291e58a9219ba8eeca25170547666df8e60a3970cf41a092890902024a82ec6f720b946ee36a80532cc946be0cb91a188ca11ac17b832aa2e31bfc5f687cd034201e416a8f3b22e141c637492e5131a4e1c83890d0a3071b3c5c650018e0a1f34794cba51ce714642574c6f9c2e1f7229ec6330a3e159404e853d13ea1b9a5e4ce7312790d161a280928b83008482744a5933239045418ad7163215742c0838d15062e746e988b9158a0f9c198834914ce28bc4f78bc906ae471406a85bb091a135c267812d094a12a434085c1115640040f4940696572c7c58087bd1bce492a4b9cac5165625cc562859318de1a4c34a849f093a080c10f821500f2024c07785b70c622c7c897908b1e5131be4b98ad7158a0cc437689d90dee47fc58f8b1907ce4dfc4ca89991172390463786290b6e035407a83571e530e345414c6f875a3e242f38fe317f125ce4b98c6f042a1a5c2d28cb498df2b142c0833106922a6c7948b1f07ce45cc3768c6f0d2e080c8c1899511720d541c483970f6e17b454151838f7e2c7a637c6f71632169463787b6a2e71a4c34a92e5131a49fc2a186e49e531bfcb37869325ca263493f85431e5143661a483ad22b216044b9916521b2276458f50d9869245642c0897322ca1bdc58c87010dda0a8c3cb8a9b076a4e2c86c89491ae21694216801515ae1a5c96994631a3f157468f516585461a4c876927f25814566033879920f20d1424e809298df0d242c987b121160eb454d94a518de436458589732293114483c4fa1a8c61afc827949b1f4145063998735002940e656b9039081e3434580863f0b7e15b42c9880918fe359458592051246309c48985970bfa2c4c24684d9095d40e640490389acb1b1c6b28bfa96a32d445585135944a1e62884c33d07b9440e20d9426a1db1b942a186e891f31d0c47c50e38b12161c86dc6e50dd6144427a453f8a7e1baa512c58b0b12024a2e6c5c70b9a18fc51250d98f621edc22384531291433e07a81a10b6d42d62f683a901ee0552847c4bf2a924e32845cae71d9317b476449e9802627a2832d0652409360e20d8d82966f165c3768b36a10f0d149995085932a035448c925896df2dbc917507f999a1fcc954907b8cd6005283ad16d159541c65d0863320a7202463f4f41a71620247a0504d8c86381a7d4c3d91f52065403c502f81de024a812c32f25a12d9e3278b6696ff4c0c5bf80929beb37d4584502395ce2b6c31b89f699a7334c3de4fdfabae07824dbc56d24b2165c98f80df01b226da620c58d18813f1615195ce9f4f1c9c21187de9f4b46bc3de4f6d8d0a422a046c435086602327b5c1bd03453c2e00a82430b521d1418345db8bc2176c2ee4ef58d2a1a4c111849f00f13bb684780149dcb5524a8f4e918d924c1a744c79724f5397e3a0893324bd396e84c8b189c8b02743a192fe9c4b4f5425f801507f210bc0b98ca69b2f33743678d97288e2ebc5d48f4b1c492ea62889153175138963808cdd1b2e511c5d786cf18ca200c16b8045073e545c8ee80d50d9e1edc4e086ed1f7a0d9438c8e83091a014c2f882890b7e0c2471285a1122a246c48c8c171d1e265471d90990f7a52643b44e2595c22b6c5e6863713ee20b43b44baf8d9e319440189c1008a09b45d68e9101262ebc2798a6b0a3a4eeca8b4d97881a47fa6bfc64315ad2d6e13a8b5a9ae310bc1eb4d678e86356e3a2801499bb32cc8ff4cbba3ea0bf465cc42f002932ce20680f328010b5e207940105ae03cc61e4c9784ea11aa2cec19f28010b5e207839f0b3a0b5c20794010b3a01149dd8ce085af0d04433836901da0b5c03c851d19c11676364859c987f163c2c680928b3b202c3ff859d0dfe325c7598799068230fc9ea9547013655244be4c97873e1e5c9834beb839a3bb25d7c01529fe484a2cec6ff0e26202c3ff8beb008a0e7c376951701aa4c1c7418221067a0d0461f859d2936551a2cec797013652c4aa484bb1cb61ae45fb8fe316e22ebc38c848d00a60a241848c530b3a3eda629ca8315ea365c573459d9346269448c8c511d1e)))) (q (q (ReplayFast.packedGroup 6 0x42d41d485ed1c1a06f462393e70241427e1d785ed1861045608a8d53188d411631c850f0a3a1b8ca36877a9fdb3fb44915027a04e101c5b18f0d0f99409e3e8863116b91f163e28c9d875e427a3e2cf41208a50d43e28c271276245448c902716322bbc0918a2315c2516464e8809162d32766408c5b182e3c5c66782f1193a19f40da8a5ca1f30ea484f47c5875e1f1484fc5ed18d11f167a08aef15c23644813880915c23d048229435162e2bbc3638ea1124624ec3e250459006409e1d79202a03f10c42324fed95c22bec58b8a5b13c6309c7778b929e8317ac74ec3af18d1031606281468c2b008425e8f7284db0734480423d9b721b541d6834915c22c6453e80e1200e2c5c5688e9d15f609b455f823d0662185274eca2313c6190c8f88915184e246460b893b132a19f43e081d507da25da71fc06f16261edc7c48e3f0da2531c0098581267616d499b82af0b7203540a38b0d14ae277c5888b03152640ec5678aa9129e0e2c118832f15da2cd46eb8ecf01820fbc21484270dde048c70a88230c9a21fc0ec93ac9c7f004c2c087b7267616d499b86d109da088ca638cf50d3202b4376863d21f23eda6cfc6d7075a457c406832916e602746194d038842461a670ca690d8133161d6802492eb17b44ba4c138b0e17ac08b91bc912b0cfc97f4147828e304c31589b3112a004c037826d1a06202461b82d3190e0ec41d19456876311ac23181bf24cd051e609862b13662254009806f04da33146818809186230dc16983b108d6051c9809456998b01bc44a826d203d304e44a801300de09b44048c8719c2515a592c3a71649235e25e86b8912b202481343b18762304a2e9caed14f64764b164439887200522c5c8950d010c063fd80af1f3a10c428e8f40853b0c041244201801e17ac2bf85870b1628941d791d1182a174c894805528b6045c363879706c60a74124801504022c0a2e9c57f0b122894838800f23a21a741d78c150b0e15fc2f5858b144a1e5c02a945b022e166414e8249002a08045898b0d1d3a41cc5674201854608022ccc253294a525c291cab324622ae2100c79704021a34876446fa0022c320d3c6d11b3d003e2e9857f001e2b9c2b48a250b12161c71f904516022a0c8f88c2712762b5c58c855d0cf21a0c3208645034e075c57391f11236345c7478ad7163215745338a2f13de45b415e80c920e22a6a064c30d019241b20d3c5d3001e2a0c2c3857f15ce15a45128e3f208a2c048f88c2712762b5c58c855d0d06075c33c86450c8224644ca8a67145e27bc0d38b0b0efe1c7c59c811b1da2465c6128b58834f174c0078b130afe174c0078ae70ad228942c38e3f208a2c0454191f1184e24ec56b8b190aba19e448c899502363adc71d8e310dda2b143639164801f15a451285870afe174c71f9045001e2b840d3871915be1c6c56e8adb25f615a47cc893b122617f426c8bb3272a2ad446b86ba834f4bec6628f98801f15a451285870afe174c71f9045001e29dc2c38acb15f615fc2c48a250ad216fc0d39071151d069e2ae8d4b184e24ec34181d70cf21934327891b1a2e3a3c48a8bc5149e285c4eb839700961354836846f091a124c0d388f3213e1c6c2cc8763265630b20d3c065104a1c8c15e400f8ad228942c3857f0ba638fc82291290c86078c8b181a713f628cc4dd8a7d17f2157449e893b127e24644898e8f2cf2165c5b685fd091e124c00741a78c8603848f88915123e309c60b88e310de24ec2fe86012a8619e433e8bf90a46069c5118a95072e012c099825305e23fb480751638c8629c48f88915184e305c49d9162a2e7080c5db516384a62e8c2e28acea25315fc2c49071144941160f18a3b1406270c5558a6d154a2a8454f8ab10aba190c5fc893d127624fc48c89131d1e165c2cd85fd091e124c06f80d9001f003c5aa8909208a20ea838c6d527e1411615e872109b938fe2c3857f089e174c51285692caa1b4471f8aa515422ac45578643261e3cb42e28aa89c7f203436887b30712162471f82030afe113c2b490711502411457250718b0e15fc2e9880d0b121b4471f82030f660e247d68a250ad2595c838930f208a29dc53786430b8a29ea838cab515be1bdc8b25045865e30b27d6cae716023254541429d853a10b41ef932f07ad39de0058a6e9bd719a48224ccd9502352c57246b58e8e1d2400a45d390063334401857f0b0e28943cb86b50ba619ac3348ecd002a0e241d6965b08661fc47e38203121a2b7c53d8aa9192b0cbc4f9490d94ee2bdc56d8acb154a325454746b590061fcc21a8433002a37043bc841b0afe161c5818e8d100631fc56f8a9314f62be4554839723e239dc5bc411ba0a6046c35a880920011dee2ee85e103963eb433985410dc51ad608d80c5089e0edc00387fb0f561ea44868091144a1e642ee85e106824a4a08dc0c50d8e1bfc22785e70afe40a43cc87fb02364aac0608a19076e1dea08dc6c7093a354c065927d03fe046c37486e5013237aa062c6ff20a659bc83891630bce15fc3db879906be07e406286b5225245ca8b1c6ff0d2659bcb3594c3076e458a838c6ff0d2659bc24e849b090259ac1db9070a35347c42b691a8a6671b545c6805323314c864d1891926372b7c53d8af923e22aa2986ca791a962a9a97fc34127aa4b1a434c86902693a7e2568e9f1a8d) (ReplayFast.packedGroup 6 0x119418483e1244d34d63cd880f0dda2c7c768945f0f3a261c4bf8e8f182e1d943ef83090756106c4bd44a580de16042528d35163e2c246e889ed0bd235a26e8c79b00de2c7caa594c09a6b34d455d8a9d1ba221445374dd18b0201bc4f685e91a8134d6037936915622a9c681ca03138628ec624c79d1c0226044bf864d18e2305c8cf8b669843395453c44a5962e308455f417580de1bfc37b858f0dda05d458b8b19162a2afc555810326fe002c4c786d51b32305ca1a868882eb01bc37f858f23fe05d4252806f0b0227b42f685e915a62c74583894f15e105d60ba806f0dfe163c252c01316362c745608b072cce2ab20bac06f0dfe1bdc2c787030dda4cdc6248ee700de129455d8b09161605d4a1d8d02894b01bc69a8ac5163e2bd4558937f094a265269ac06f1ad234d46a04d698e3651046b44d6d963e51045848ed11ad32bcc56a968d1ef935065628ab3129e2ada69ac71b168626844d28c711d1e4dfc6ba8a9e98932c6c58e8ac1160e2ab438d8d3526fd311e759809298434da45554bc782de024a5bfd2bb241e0daa5a3ce7714d923862c084f3093a2382592cb1b155a2c745928ac092e72ad45508ae7257e25ca592c42112e70f9c8c3490b8ad639323bac9731561163e2c78b251741163e37b858f0c7a1bb43ba890b162a1ef4888899892171dd4485858f168e01bc31e86ed247a33cca4f4b478dee47fc37f806f101e1dd40b886ed08362d1c1f083db07b21b7c3cb86211c060e2442a4b478eea1bb49234b25a3fe05c43818b248eeb242c37f86f70b1e47fc0b88703162e2c6c3ba8ae5164b160499b862109e624161a287988eeb28ac0378b1f155e27ac31e81810eea0e3c3d0898112fe262440b8c171696390496e832f0cfa19e432e85551fb20afc8128a5c8eeb18f4515806f163e0604197838f172e1e844bf8989182e2d2c72092dd0cfa19e432e855514b9163e8ff81710e02163c9c58fc48b1f47fc0b88c41068a1c0c37f8b7f120a024c017819f0b1e1dd2485d1ff02e21c0c38092bd12163f1436f8b250c4631042c78092964b47fc0b88701257a3f1419e940f04de0054a438798921748e4ab5490596fe521c2788623032a05e403c84e101250d161a1834491030e8493848558a3a1194231819b05a601e2304c5bf0c7e1824a1a48139326397a3f1d3f727e91f169a9851d0f9d17fe2138f350fc5149686f8d910cfa19e463d81d90a4a21e447684b485ef0bdc9da455192fe242c60b82f08a1303dc9a983a127064c0478643f78726261c4bf804f17222d2c64093051ad204443c7879123c6431c79a884a847b008c2df85ef047a2c6401183f719fe268c6568550887f1b2416b91e087ef10fc2df823d286a2c642c98023162a2afc6738aab071e0cbc2a8898112fe262440b8c1716963204720850900462c54555812314b6288c17885ff1a820d6415f8de507ee235446d89211102419a2ffc2f1222e204c072885510b2248443e9066887f16fc11e943516322b440118b1514b6288c4f18551130225fc4c48cad102e305c7208f171e2a0bc47d99081222a2afc6738aab071e0cbc1f68f831c6508f656880230b7e048c52d89e300de2bec2b9863f047a2c5c2a8898112fe2624656843f18e2244c6408e410f7a1f043008b470cfa0b0c8078871231d15463ce8b1488df0114262443f8c7e15cc4c0897f131232b46388c811c823c5c3e08ba7210219f41f48ffa847b095458641ed95a250f40118b15160a16fc52d89e30f3a25fc640920515f601bc58c94351a8e0a3c2e7878f1ba21e744c38b912b81008e0118ad1047a17ac3e28013160a2b845778afb095a48044918c271b22124c247863f18a224f44938b911916288c4f186790aa2244c2b691b70bfa07b405b8904847b08f4404823d004648ac624846e847b008c568823d15de1f14582801315f63fb4902423da3a22c643e2802300262bec5708b170ada2b445828a5b13c62c94577823d157e108432187e11346268448c85fe847b10fc11e4b259632296c4f184ad0ca638e46458eef124508f655583af0f8a008c0098afb15c22c5c2b68b0514b6278c11e8a9500aa08c41c5908728b604149ad88c3184e17fe777859a887f475410d91dc852f2c145688dd318a24d6c90281051aa62bba08ac10526b5008e21f802315560cbc3e28b050bda2b4452d8a2313c60ebc9b78b190f6e1b5424e8297152a524c57d838b0bfe2bbc2bf811500ce3eea2ffc643046212b42b9920512823a7c4958c510e4e232c4d185fe93db03d431485b6887f10fc58b8809206910fe7098055188e17b44f680d5087d27b67098055188e17b44f6843f875e10fa4f6c0f526de2c943e280232022384c4f68ad0964b384c01187bb00aa1f1462385ed15a23b243d5936f087e035407a8b19292627b42bf92ab161a47fc033904529aa024a4f6cb05152a08c45558aef286a12b458691ff0d32080c4c68bc70dca1e3c38c8940887f02e421f460980de2bea011c5ed01ee32fc6b686090b721e5c2c18b250045182665f8d6d01ee0ea42f68e0d0f2e0cfc9668c21012614644f683710c122c324f6c21d04f227b403c4e0d81ee0ea42f68dbb23f62c9410e80930906126486780789adb0d041108d6c997f03dc1d485ed00aa27b470690b5037a44a476e81210682127c8fd8cbf06d93b7676e8df6a253)) (q (ReplayFast.packedGroup 6 0x1a7c67c46758be25492252c21b271e3cc4a3d824885ef0bdc1d194d285ef0e8c6d380ec825728547d1809281db0bdc19e8701254a4af437f81030e0647fc37b86ed14520e8c048836b01da1d3c04983dd07b21b7c36e841b1976024419e92a31706121c512866d1fc6152c2a6812b161638ec54d8a8315ea08c41c885c282573f8c095947316122b945798a8113463b448c493ac85ef1bfc08191ff0e021bdc37682f701f2294451483a3273e545c3cb837114421a4450c85e71fc6129466d868889fb179c2bf90430d16286217bc8d1067e0d04049846d065a1bfc08186f705ee27ac58b8b1f14562b0c5848ae515fe1c6c2b68b43134626844d38eb7123222ac4898e410c0217f45fc86790b36165c34380b709fa406217bc701273e0e8c468832d02061bdc37682f70daa1a341b880d50ce9192e5488a951512240483942f7a73e0e8c3db87bd132a263c60b88e105ee1a2499985eb0c9603541b8820311fa24040938d629203190c54741278462049a47ec64314ed238648c939f07462c644038b0b15ce166c06a951706e22a6c1018231024e2a0c9938fe3287d049e6e988990722097c093838291a31bfc08187030e021bdc37692a307464e7c6db836b01aa129433ac7bd132a246432588071e8d192e3de898f182e26546e789190d124bec2cd92590f1e4bac97c8afb0e363762252cb1f15862c2454c8a812a960cdc7689170868f2c5c58f8af316122bfc49a8ad485ef3f8c5b8812b0d124c3c95f41fd88d60bdc232412b99b651ca081c70300de163c07781fd02562344081412b83fa03bc2c7806f0e0647fc37b812b0d8e234475189331b2e0e8c63492bb175a024c279834711fa17c402a8f9f0cea07040cf814e88b3106c23241fd88b2161c25281fd00de03bc37b858f0e061bb47518eb301260d1c31e8d510f3a2c1c58a8b1d20e62b4a22cc4a5173207f407786f70dda192c22c8de5257511660778ea30b1e01bc38186f7012613cc1a38fab08b23ef2468c58111c22854623464b80de2c1c58a8b1d15e2253c56944a583fa01bc077858f0e061bb40958e2d163a2b04a168cdb1f650d1e2c688d083fb01bc07786ff0dee163c3818b1f16362b0caa58175161207f484194410257161c09541fd872a0e4c5408cdd153105d658f8ed11a2504ae09584f311a212f4ad1816fa91a535a095ceb51d66484a077c06f0dfe163c0ba80ef094a2c6ca2f8d03155d03be0ba812b0b021c0c2c788e1266e01bc8ff86c70f3224cc0fe834702de03bc62585b728162dd433a44a58dfe04ac2c0858f00de1bdc8ff86ed094a27b42f4864b164a2404a4f93770f3a56244bf4b25963a50b459249018f4249244bf8ab12b122a8a325cabf15822b145598f5b156d1296037858f0dda1294a5f8fd31c051296381812b266e16040ba86c9094a07f43cc44a58e06163c09588e1266e16040ba91ff1ba2024c0b780ef189616dc2fa93b1255a547a095c6ff0b1e1bb4252864b02562c6c5608aad15c6240453f412b8dda1bfc037858f0c9605d4363812b168f517c5a38ac515ce2a0c54d8ab1072e038448b4b4784a6543c5a38a9d0f7a03844ca89c1923222e42d08e53204904ae37686ff0b1e01bc37b81750c961c0c363893323fe06044e0876102d633142f893f30b0e3ad4331832d11a2188c30e8bb701261b6c0cd8203019643940e78227083604ac5728aaf150255141c68c5882571ef44ca88b902562b9c5419025156104ae3de89991c82263c5ff89971d1e26546e9837f070e00ec0958a6d14de29f47028a7082570e340958aab18272cec54f490181c23872325c64b094a01bc2c794bf0c9605d437f86f70b1e1c0c3638c13126624043b082ff249e535c78584f32b1924ce27887431266518a609c02300de304ca52945f296e1924129950f15663a84862464b894a05d403786ff0dee163c3768d350c9627ac58f8a2b16362b0c5728db906625104579954b21c12dd68ff816b16ea187436d93b11fe937462788e448c97048c03786f70b1e17e48ff81810dda1ef44ca8999123239046e88a2f16322c745628ae71b722bd456b8b6d0aba2fe4b3986830c96191c43c8a5d10e2059420e93dc9ba31bb42c786f70f7a2664720898f182e048c8ff81811ba22b8c55a8ae1141e36e456c8637185e467c32492db1fdd3746376858f0dee1ef44cc8e41131e2ffc4cb8e8f024647fc0c08dd1162a289c5608ad31c0b15745fc86830c9e193452e872308461da416f94ce9ba31bb437b87bd133239044ca89190d92048c6dc80231d2a2fd43cc832d1ba22b249919225198239aa6e8c9991c82263c60b858f23fe06042ae8bf9244a1a0c327864d14262adc8cf8a5c9a6b2aac5578aad1b721ef47fb8e05153d129637f86ed094a399c55744a580de1bfc0ba858f094a517c681cac3163e552c1c787a112fe305c5a587df1fc21c64281c22727c91296376838f1c0505d603786ff0dee163c8ff87010dda05d42528503162e2afc2228aaa8a0706043768d350a0637445588aaf1a062a726e8c79d131232bc4bf8c17130e3a3c4c08c710f7a2c7c5158ac315ca3b448cf8c2f0ec62a04198839b004e2e5c1f18fd88a0729e4553839b0a0534d669a8abb161211145534d358dda34d46e88ac526d22ac26e8cd350f36203c37694e9083637446f2c3891c05374637681df12f6) (q (ReplayFast.packedGroup 6 0x3db424a454b8ada33ec5318a2b13d61d8c3b2855505c6159c33e81ab14ba3f642a5830f1531159e3b282e30ec615546ba8645148a212c4738bdf2ce21a1460f41998dfe1bdc58b8b1b0f3a262472089871d1e26044898c2715ca040c3198aff0ada28ac4f591ff03021c04376856703a206640ef867d1502333431e86450a962abc54c85990eca0c3c85d45678dfe040c57f856d1636166c06a86f7162e28ac4f591ff03021c0437685671a8a152c5578a99273e068c0ad85c70eca0c3c18690bb0c8a04622e3c701273e1bfc0818aff0b3218f48db45998e322c6c7b287ef088e294ca3f4567962e28ac0c086ed15aa2fe42ae8d750a6a1914b0186828a9735142cd8aaf09fb0354a8b437b8dfe010458d810315fe13f43ce8af30ae625fc640955680831bb437b86ff23fe0604081804100da05240a6837a89fb2bfc31f8af286f70eb44278fe30a961ef44c78c1706f613f4068897286f72bbc1bd8af489fb3f8c4cc8e41132a314448c8b711b22171c2e584fd223631ec07d8f03035212540ec888311d5152e7f189eb14562abc5728af31cde37d227ecfe316e2048c2a587bd131e305c27e8ae115ce387c56e454b8ede21ac6fa44fd9fc6265488d8919231252aa0a6c14900da1b5402081030dfe1bdc5c6814d09f904860908a8289fb2abc57f8ae5150247c448a8c1700360d1e75b8df4829b040c0a4806d00821bdc376801b0daa2e343de8995132e266448c8e8f1c82408c0a68ab1160247c4541414d8242053492c80e121e641320a4c06d0daa36640368e130dee1bfc081806d075a213c1a38fe30dda0d043de8995131e314460b814915ea4b44b45414982061bdc376947302922c14568932915dd0d0657d8b0115ee0bde565894f15d10a5e86c8774831f2a940058ab88283008c53e412194e223f484940ff951e473c57b406d80da048437f80410dee03fc58f8aaf16122a64768814081ff048437f86f700da040c02086ed04a603fc17b414d95f62bdc86b8aca81ff192ca1387bd21e626544c78dd3182e1f84197838b16f2358a036c1210dfe040c020870323fe1c0437b86ed08360a5c03684fd0c66094c21e938b12920d0483c958d0db6530c00f847f01fe0bdc0c7859908c2068c3d689b50bc21e647f1814d07aa3824375418f8ace1bb40e8818f03b6512c15086dd0ec2152c31e911b0f7a1e0658b8b0920e62b5217bc2f7163d166638187010dee4e2c4a4846720f20cac92d82f329861baa27ec06d052e106c090804102061c0c8ff87010dfe1bdc345843d27161bb41a08f59031e076c1ec944b068a0a8436f876117ee12e45b887811fc62d440a687bd1c0e265438d8919261a2b721a0c32b24b60bcc04e809907ae1bac33987971a621364a248b710f023f8c5a88341029b053457943419f4a381c38d8af680db1bdc20d81210082040c38191ff0e02077c0368341087b16641b14341875e4e2c23091a106560bcc3d483db0e9e5012036c3af23fe077c02a829708361bfc081812100821c0c38086f7182a18cc7f18b7106824e2c03684611eee0cac179944a86834afca52945f261e1a2214bc1210dfe040c02091ff03021bdc3768297294a52543de8997131e3a3c60b868903721f6c48084211cb644944e38a0721750a5e37b81210082040c37f86ed052e2c5c58f8b0915fe3b441a08ad4852f0ed417b829715562a948798a9f0683190c6378d74852f0a5c54a834115110a5e0a48b0500462bec118838b0f021ef4843857f0bce265414b93d882930d04566814915950d062ae87bd1d9e26643ed915085ef2c645588a9b1a3e2b5a0a4c71b20990506197838b246d01ae34b8bb700d63ba2090c2f702421bfc08181410fb2010438186f70dda200cb2d8ecd0b86006c19583af0c7a13f45f08ca107c210f43f8871902920d0407688470f850bde00d87030e021bdc17b46dbab1a120c83c412180360482192c78f1bb10c1e15083068243050438191ff0e021bdc09082f79006596c19582f6824317c4401965b03be0ebc2e1832b234211a40ce8435064a0054090801d1499170e401965b0fde1fcc3a384350ec113f6b2d90b3002a479452685411cf61ff43cc42f79006486c93d938b216647920a6cb1716122bfc54c8ad51a222a020a0c80302810336066811c8283010408191ff0dfe1bdc37684fd00aa05043f987f10c7a1c643a386dd0db647942638c0b038e070482a8149029a520c1a082f7068a0f7a1a0d10d15910bde8868acd153e29c45598a8907ce0e2c11885c30f7d053607a85ed02a105265848aff15322bcc56a84ad046215cc4a04141a3fe13f402087030dfe1bdc20d936f0862596c21a80150e8e1fbc31e854129061ff43758799051615a40a08aaf16122a645798a811ff22b520a0c141156e2a8c8ba8ac8828303b44918c51119e24f45fc8a9f299e2aca076c6b30b96351c0868a7080830bdc19e80ed02061c0c8ff86f700820e9c8cc822123763e246c486d5266605340a0814906e2384c34b819329861ff438c87490e8e1f9c43a404185ee0cfc1a080930f2e03b438191ff0dee010407c849d0b7600bc0cd83a310064682020c2f7068203b447083a900aa01046d3406d834650340a7404192660ea48ff80f300820664a02814f0f5201b2499c3a923fe03cc2f58c1502b2066402048e181da006c33a48d1932a) (ReplayFast.packedGroup 6 0x29bc0358ab72a325144291869d147e281c54e8e8d01c20e346a68915123e2d2c640886f117e4d6c8e492230266042c81281e510960944038486d988e01aca8c8ab700062ad4404880315862b1462d8ea1124501ae4368abf0a462acc2ae806b158624dc829861519f101ae291886d000635041d6884f158a31bc35c871900d605ec2628ab9117b1bb4826406b8a4631bc35f82270d721c646a083ad109e2b14623886d157e2acc2ae8a6f00062ad454e8e8d01c20e346eb8b3508360f8445e86970d2a146c03548bd84062d6c8128461117a357e0e88e4298df148c6a08c4714de000c55a84bd176e080c1108a9d1d1a0e3481289f311722ae44ca8c6f0f7935064368abf0a46311c559855d000629bc4e38a3f150e18540258cf9069248fc7b984a309aa23dc68b8c71127e465c3e087bd0d06075c9a14cf98a46000c5db8203188e29bc5598a8700962ad454e958d204a07d445d86bf1a2e3f6a64ecea11275311e623921d1585311e4368abf00062ad41d78ab31b4e30542ae8ac5156e2f96750893b244921b643685230d960ebc5f2486d94de21b44ca8003156a148c3658be7153a03842278ac30f7a1bb4623891f117e148c3658be7153a000c55a8d350d29311e0018ab50b421234349486d80062ad429186cb17ce2a7407089c08007311c64e8d410a461b1c0018abf10da0eb46af486d9566000c55f85230d8e2b0c64e8a6f10da2b1403788031572410c55b924b1c563982436cab3157e157464e8a6f150e012c29186c71a8233e42bf85e70c2a423c2ed84a309aa23dc68b8c71127e1ef44fb8bf90dda2ae431e86951d6a2eec0fc80ca8007148c3638c9d14de350454e880d2caa000c81f90431f420e2455b9519044e4d6c464890f1cc22ae4037886c9abf009464485e7158a33e45594c9d993a148a6a0c52321f20e8c6a092030a4535062918ab31c6a2afc2ae8a6f1a822a1c36792b10bce2adc6b48ac5244a192449e893918a2305c7ea8d7b0946357a6b4cc890a4535065378803049a148c5598e35157e157456286c718c64aec9638ab7094648943248da0910b537c836486d8a461b2c2f68abd110a21b48df4d1f8bda4d2267ccab70c9225143ec85230e321ae435d886d8946089c4364c9b83ea08923fed2190f31196632c8c9a8fd32de43c88dd88a471ff455f87e900262ae455a880d0da2148c5378d610f662a74746838913e6080c82e8abc8ffb148c55d8ab319f22adc25687e9156a004c55c856d14de014c6ae8d1f12461b543fe83ad2332205c9398a9d1a6b080c8124d1f956629bc543804b156e12b451f8a0704620e44a8c93051aba38dc4328927227a3d848a24cf995662aec3f48013157248c468f8ac48fd32acc2918a6f1b5e2afc6b48a87157633e42f38ab71a8234443f44cf99a6a0e8c5598daf157e157455d9525158a35046318cf91572190c4fb8cc399861a2269acabb1ad22a1c6d78abf153a34d42918a6f071608c45598d410aba179c060848d1aa636e683681052ac223d269ad36f156635a45438a9d157629bc7fc8d349b5f36bc6b08a9c9b5f1b4455d8d69150e20348218ab71b2e29bc7fc8ab29b2f17b47134d69875a31f440686d518c62adc42785bf157e350455d4d518c7e36bc9024d35956e347e00d8abc9a2720343d84c479012311a291c3af0a46340e3688be48a472aec55f8d03156a004c55c8523158a474455b87551565340e55f83af02462aec4e38a3f26de17b47098ac5150e2acc02a8d410e361574a758c151dba2b0c54e8cf91572190c88687dd275a175c37786f11346062c5ac8dd310f63a340ec838b0cb933e671f80ad0ce205343058cf1a5ca470a66dcab3240a2ada351c7910d460e0a666c62728a532c660b8f1498df1bb400986c7157a50848e14c59a4320dba623d029157930ee5dc840d21fd307e7e4821b01e1037e06f8da888f31e844c08c7108f230ea5d6c64f25f92dd66138eef24b106e68ff8ef4836706cc0dc94ba96a34dfc5a0d1ad299d2c9628d8716808b01148f04a2198f6125250ac1cb278d27b696c80ea899313242cb49a98ff61fc24c1c0f10f3125ce2ae8b16822304444d449339ad22c7a3dac06f0f6923f63c891e281db16fc07648e1889e47d2441c64919e121d60378f1290d701bcaf4484780de535201bc44f006d204e3a088128ffb008483847c380424fc23bac33722091dbe3cb89828db738d46cb464b8b0e3a522e3c58113d916362c691308b3316345a045859c520d120bec7410dc503c62c1817c812703c4049416d82da024a0b3c167012505ce0b9809281cf039c04940eb81d6024a074c0e9012505e60bc80928197032c04940c7818e024a0bec5850125030e0618092816702cc049401f803e05f20bfc01f02fd047600f811c803b00740be454b95022a646588ad486f747fc87643478ada124c67d419986f6066437b86ff00822c5c58486ed068e152a2b3cf8b1ae9152e5a78ad51c92261a1a3c57f0dee1bfc58b87191da2259c1a3863d1eca39e421a854b1d0a17942f48d308a97040c3809153125e07fc3754347969e450c56a41998dee1bfc0208b1b06f616fc58b8b0902062bfc5318a2b23fe060438086ed15ca15b43ce8981130e25fc4c48cfb184e3a3c5c88c171c820d1c0cc841b0a961c7c38e8f650c7a378c33e80fb03563d8459c833711ce))))) (q (q (q (ReplayFast.packedGroup 6 0x23dc6388e3115620e8c31848858afe179c56b8a8315364e342f0863d03964b7c2dc848d122e2c642ae8884922f179c3688d12921f179c7628e0c8eff1dfc58547f5a6ea2f2214bcab10d8e0a5c634477f95ea1dfc3c7879320951dfe57a810d095a08c46ae91f712561e44465877e8ebb071400e45438dca1ba42a184f483c33a5c35c41bf90120e8c207846308d606fc93a81e08ea3165c350c48d1791162e67e90de84f7492c567411195ea4b447f1858a80231d44008811104f65974589427b84f61d7464486a08ebb044413d8ec90ea22c3400887191fea1aec25182270eba0e241d1890f0e321aec7fa83a32082526c40185450fea106c0378ec91d3d243e56b8a8315362bd4554855d009604349ad8dbd09a91dfe40f8af48ebb0444008875c8ea3044400887512086200c589475f868a39da3a8c719022209ec35d80110ea21d766d38b128ea30e8c76b46a180222c4a13dcb0d00221c643bf827b16223a2c4d48ed10d422c34008877f0e3209ec58889a9083604443fd87b300de24dc1d68e9e8d432c0c0088b0d0efe09ec0888b110ff61ec403785eb0bda1a8213dcb0d00221dfc0888daf04f51a865a38ace84f729ec0088b0d0efe01bc57c81110e3249ec40185d3000609ec5548e8d1c620e3459a899501c231446ea45d591ae54ea2e9c3a31b4d004658681110ba600447648ade802317540088aec8bab174c7a094c6802300445888111159e15745f245d380222c442e9893d12762e7463887bd298e1c64376875d17923fd424684a3099e2b3a2e9c0111622174c5548a7b0e421c8c2ea8adf01c22eb4197838d166a1a841f783ed0dde3852350ccd3122e394c57c45d58ba629ec2ea8aa915260e5c0088b11298e1c647fa84a31cba2b3c81d82270096135447b88ff18e220bc3af45d582223664576903b2449174ea6381110e32174c5498e831fea088423f8045176d174e126811114f60e8c3db8acf2076012c2e98d17127e2fe44fb864915f22bb463185d48d3f0c3c3788d728bab004458885d50be1174e81d8acf298e1c6426a84a31fe900460a38af9298e044438c9007126e0e241d78aa914f60cbc2e98adf00222bb44f982030ea1174e08888090fb2531c49b8aa9065e401c1d78389190e051c57c90431fc62bb42e9857308361f2c950411182221b1ca6341118d8e2c0c76a869f0e322c4c4d4841b1d1618f40a3803715523a8c08888c915da243c35040378ff6362401b46a1828e2be42b98d47159d0446589869f0602000c19b8ed515da051c57c857314ae277c50f87190ff64e8c745866f0a4226a420d863d159e12b49028db50636249c3508b9102220e1a751c14115f63a8c5774ed58d3e1c6458989a91d163b4621986689d774a543344eb582822bec5778aab1d47404c7304e9f95522a4c57c838b065e174a1d8cf0d005e0b4c1d84b4795be2be43aa8aec8d3f1b1c34f4977821a430234fd4c7161a1dfc037869e8eff1dfc585469f961a2c4458186d5159e1c6438f871d0efe287c4ef8a5715262be493d8803000615744bb8adf0ada1d5485e804b066e1a7c49e899517f2466c32289208d3f2e74455869f09a925de3bf871924f6000c5498acf26de29ec6888aed0bce549455480c11c6212344bb491d9da22c2230ac6c70c291c5e1f389f08bab01bc2f580130d8e17542c3814727a62e8400186151d3e2f2468388c5123a1c5c3de861f09f626544c7899902b653345ce8c1717fe390458684a3168e48fcabf93bf05ba3ec46ff8f2301060fa41f58e149d3f004c36386150baa161c0a393d32ca125de4ca8b9d12ed2f26363869292ef2a4c81d953882430484539863715162f2481141218ada165c48a891b184e246460b8d171276265409087c10f7a0b0c4bb8a9b21f62c624bbcbad0c862fe451189e312ed3a5675a8f71112939e639786e497032e04a07861d0c42150400a4b8182ee2e02647c5e70d8e0302318c36d0446323c2dc836b093a48621b6c36d0c620dc273bc005174139be390865500b9324e2c09535282213ac37d86250c4228240bc4bd7821a128c96b8f368c633ce490c4417882e105678684150c61105e60f8bd7187a03e420b85bb0d22127462c4bd79cde2f5c6494e6f983e16ec5ebc49f2a6d18c63188f0d187a088c5eb836f1cbf486472dc49d0d312f5e78682230c6230f42d9869886bb2f5c1ae454f8c82153c33c4e539742000a726cafb028247c455544a5867a1e64512821b054612947e3837b0ead39260ce83da859b0b341ed4c6798ce1f92722c71f2cd938e600390009c6f0e2c1c88a6c8cc33e84715809d0132090cacd86611c5b11fc83c4e2ba0be3e82714ca7701c22b6a5a0cb411c6110e621c87f29c3b179c75d4e0d9d760302704c79d1c0b25fc60b8dfe8cd319a483d4df5872a29ea00cd6891bd600626f2ce6115d937567308ed49ba3198c32f80149b5f0ebc6d347758eea36866ea8cfe9ad3094c0014043897a12fc0214d4d8cb64c926a0c80d207d33e6402873726c131be39b86c520d62014855928725a5316e3219082988f311c0e1801c988f432c0e1801e980f0fb47c187be96b71b245cc492d953a000c5608e8d28b921be1c7832f194921b63928c068a470e3c128c3ef18e9042e366832900e33e143c3406b811a24b43f940038a461b1c001886d18c9000e0018ab5188e) (ReplayFast.packedGroup 6 0x251c5f9c06f1a1e2c7c08d8cfd163a16bca52870d1c7a1e844c08c7117e6252c8354bf380de046c58e87a11302205ca528ab1065e080c112835506860f8464b84ec8e1b4cdc31488c50e1a0fec5dc849d04320b240bc834507b9251e03786c9128e189c99b862912ea087c5dc812e928f01bc3649069128e2ac4097894700de2fcc36487c320d22c7c58e850b1a16292400a8445022e313456284bd02f20d14217901c97e701bc3649069163e2c7457385af15ea306c3d049478d9201bc5c696550955227e36a8b988b5f16bc0378bf28b5f01bc2d78ab11b7a470c10f89b3266e2c7c44f8d851639227e0378ae72386087c10a82031562004c5b48ba1091a000c4a383e7113e265448c88b923da382c8c18a829b7b046c54d8399163916be1c4806f0b5e36f4110811b15360e4c58e4dbd9b7a0dc22d7c06f1b962c7408d8c570b5e004c26286db1625372e0cf806f0f36372c11189b300f2147428c812f19fa1a4a6e5c06f17e6470a6dec02f238536d61c98a9a9b0b01bc1a4949e9a734cec16ac9b30e2a086403791c320d2482416a94a51a2721ac5894cfd8d8a2e621a5c34b1d4d2df60bb8b7c992f3c747af8015085e09bc3c64c4f8d9a2e625e9c55517a530363cb9311144921fe0838382835706ac6ac41ad885a564427595a8825f2c7456b8b190f3a261c68b855d101e2d9458f8c0d091a135c26789891c822e444c08913102e309c37886ef0dda299c4f78a2f189e378c341863d0a6206b40c5883b107e208c69e8921111e21fc0ec804b025e04b454d85a115ce127424f8c97160233f434a86c9161608d4253820d0af22d5426e8b2d0c0a058493b4cfd902e080c1108ced1561325e43991c2989f2c743ce898118e2564a606cb1f0de21bbc3768b1d15ae1e744c48e41130e345c642898118e2157458f8a6713de378c34181d1035a1f041f0818b107e208c474887f03b2313c5738a6713de28bc34986990406303454d804b1f9e135429880c8989f27bc2c98f4f0d261a640258a9b181b09dc64b4bf382062c4a5caca6b0cde186a5c5c79d181a1db25b2cb95163d2d1e08191c294a303e461e49e98dfe2fb487887cd1e76346248bc32d171522ee411883f10ee20642388c9e826f062c0c68136913f574c56248818042150a439c215043e01e45e38c4a8eff1cd4372829528251a8621094268a7b190c57d41579d1a51d20aac10302ae0552252c9a71c82268c62889191b2232349428c7b16da43246e44155987e1e6208dca9b023605542528ab107462a0c56b877f0d8e31a458985f114a206e2252c1551506046c2528be115ce2bd456b8d4b122a320429e8ce50955129658984a526da2c7a252ca9b02aa2a0c1cb834915ae012c08d88730dda129447f882f0efe1b1c7d08695044e4c2a252c15515062b5c08d8af51536129458c855d1f5e1a8483644a595362b5c0aa8a830096046c2528af490e71eec54d8ad702aa2a0c025811b15ea21cc5f98881094b12947798ea891032c642ae8b2b1f5e41b408186a18d422c2a439c7bb0692046c57a8ad712e221cc58c8b2b1aea040c38c8d85238521ce54d815515060d2408d8ad70dee41744c686e50e5e1dfa252c4a3095a40545854155894a3c7c0aa4807893a24122c1c5830b6e16d407a8b4927091fd643a9515266d05562528cbf16322c4c5588a9b0716046ca5283af15ae0cbc2f68af518d22c2c0368231095a0554482849d0b721a6406a8203131a0d643728f3d1175129608d8ad7095620345b284a489572b9c57a8ad716322c4c81c8b1f09561b1c750893b17f23f8c5d081030fe912ae2558ae68a7b2c2c0098d38895727a458544a5889e2c7c3ad8ae715ea299c4f78b0b00262c049028b7512450a5e24690f082ab15a48588dca824303dc318411b82360484a758b1e8243046c2f58e9d00aa046c0908ae71dba52943dd8ae70afe17ac8458f1f16260524482849d25b2286442390448243046c0908b1f0b2617ac56b80551536299c4f78a2f075e4044634880d1616004c58c8b131602201c0368297087a000c0aa8337122a12ac44441558b262c7c1d785eb18d2004c40384a52022203458985971eaa1234a0281552c8e1a640ef934d00f213a429e44ab8d0e1a1448a891b12322f144718e8f132a12ac34f919b232e40dc69e84dd2bf9129619f821b258a0da47aa83e110e510f6808880d0bd60ebc634888100ea129214bc11b0bd60ebc634859320222034589806d00263054100843d120a019c3bd8a3908fe54545b44121a9d6046e08d8121101238e4589412182360a5c1978ae71506038454d8391163e22745d081211f5a080c82e8b12913b2214001412182360a5c1a4832f001e2c7c56b8a831742241458086150242123444e42979562358408d8ab1052e2c041d18b1f15ae2a0c5898121091a02445128b8300060cdc44e86c70c2a2f2444a870123fe4e7c907953c913b2c4c54d8b190722012c585806d04621a6444f82030946097c627889d020a390497a85e4910b0f9c59a42979d2a004a08dc57f0bce2a0c56b8a9b072222142518297161608c408d8a19113e1b449d2489f9536012c58c8b130aba01b426a869911fe080c44f411b852e221408d8e0f1de10a5e2f38c6916260e8c14b411b910a128c54d92a7093a12342bf85e715ae2a0c0258b13120a046c2698003163e)) (q (ReplayFast.packedGroup 6 0x1a443bf8a63049a22d4037800516a61ba444f85812985227e482889e916b1b94374874324fd227e0058a3e8eff0874b3786ff09c6080c349848d1012297c3bf8a3b0feb0e643cf8c0321d51dfe207950921a2293c20a92e3148d1d3eb3792090dfe1a4c972850d29863c34a9b44ab87261e7c222c9891c82550a205c4bd0d86177450a85e0843b1b1c52186c5043a296c52f80a7014602a43d189871d1e321468b90eb09ae080c2468f2b0d310876363839314bd07d671692e6825f46741884005888a00142558045141207d40888b1d0efe30fc097821d25ca13ac9cf8079241e2f1c30e81a30c7a07446f0867c825f1eec088812f09561dfc002839f0222313c194850b05021d3c205956904951d3e25580050efe0e7c0228a0903ea4a24275939f0fea1d3c1b8477f800a0e7c255804514121eec08882130c32313c194828103f61ba4275939f0fea4ad4108874e8c33044409740058f7604440978a9b03ea2b140888b1d000a448c5584005913e12ac39786e309d61b947bd8045141207d40888b1d2432001403990b9052a30fc00a957f0c3218f40e58dd101a61dfc0748c52800b227c255872f0dca011450481f5147a00143a7872f28261b8c275939f1412486445a9579187e2f1c1b5861d01a60e847dc86c2800b4864002489f9536011425581f5158a044458e8b0b22462ac444f89470b022cac27589b29657282490c8a9b02222c7403c939f1b6e03e49fe8a83040608c49db8ad6928f227c25580451412044458e81f5158a2a6c5859123156248645cc879d0e9e251c4d984eb09e201e49cf88b5279255e48a08321178e0dac3c2845d034526ce53595792511251e0888b1d13de28bc5338c3f0b0e55e457a88b500ea504c38c804e916b01e49cf816b10eb076c0d1474f82222c743ce8981184e2b9c255804503ea03543a785690b351d3e06a8a092abe13ac03c874f241e1874abc809910e9227e0888b1d03ea2b1454d912315622e6425588a090eb2b9c6e88d8715e91dfe56281110a161cbc12986e50efe42e4ab7939f13ea024c9fe47f5a432025a222c111163a07d45628445156107d60fa84ab8dda1eec0888b6483eb1eec088812f008a3c747af8a0903ea4f241a284eb085e56a20d6c4ab035a1fd427584f127162df400a47f5a5821fd2255c345068613cc3fa4437a66e2e520fad2c110e9046e36a8d98822307d40888cb5023507d636a811a822307d40888437189a2c4c08d8b19075a1b3c8038ad70b262f342f384ab17921a5424e8265209d12ae3768103165507d60888437189a046c1d686cf200e2c7c58c8ad70bda014c5418593179a0a24143820303ea089c08680f109562ac4197838d0706230c4648817223a39041ac8ac5166603540228451137112ae110811a822310dc2f68053023604448cc8ab0886f10dc2f584aa886f046c829805302360eb458f86d5128e2ac458996650db64782088cb0b150627bc53385930bce2f3456b89b3127222d447a889f040612b4541838d065e0d2408d843716322c4c088855d26da133c58f848d06ae0f841f38ac5166601142c089b9010218845c08b7389e60d12599d24b1601227e5998593179a227c56b4b3395060e340098fac913f16fc5858a83071a046c1d6832f13de299c25685f1136622d447a835906aa0f84088880d0652367c44f84628223035458c855d099e1354246812d022201144dc49b3895a04341c68b4b19024d6c6ae91c72b6247a4b054947928e12ae62684aa928f0cbc3dd8ae70daa2e3454180e1071a595460d8b011f5a496410189190d2a26543768e3a913f0c145b9486b8aba3d3a3c6c2c1278a46d238bc49f12491c3657c86d78d8e28b42e1826daa9209b22d7c09d01322cca276c3491c6e44ea239c38d1c8d117e38b8a76886f457c36b83ad065217b45f442d580de285a156c47321b905ee24a8ddf09690116037804503e605ec16a8b1e83e701bc5cc889f023505ee0bd806f008a07cc156801316264cdc081821f23850ab603787bb025d07ce03787bb023604ba0bdc06f008a2c2c2d78a2f0eb605ec58e81f315624d7c99b8ae70f4226044c3897f184e31c46428b911696252c61191c30d262a6c101848d0462096c63a859726ba1e3c3c9921f0d521aaca3f83830a6606d418941f380de01140bd81f3163905ee037811b02f6004a0f9c34900de07cc573817b0e1a52920f9c06f065e1eec0228b0b0b5e27bc51785f91e0a164c22287a121a62b144c0898712fe26246138c7125de3204720894b09da3d7c78e8015034a10bc3c6863d0c16374433c867d18a61ba457a8be123da4944091828b086e351c4858c7b20323fec59f8cc1041207ca0bdd3370c520ab2022c06f10d6117c4a3811b0daa3134022817b0955117e69c845e928f01bc58e85af163e04bc362935f266e1e844c08c2718e2252c34984c5091a47b468a8d1890d701bc4358c4d1562343c3628947150616bc4d98ae701c22fca626d65502352fce58f8b1d0f4226046138c7125aa16824d9c86b0d8a4cdc3148bb9043e2fca435c06f128e21ac3139337025e046c36a83ad00a610ea435c06f15620cbc4a38a830b5e2b9c0708c1b136618b469c8c3d08223434b1a88c516262d6c43594a4983701bc58f812f174222724a3c06f128e046c60d812f294a26cc3168d39187a1044b1a8d129837) (q (ReplayFast.packedGroup 6 0x2a60528a1b0d8e00f401d8c630152285c0378ba1145e281c1398a031c6a288c79b88c70503345c6b74273814a286c3638c630152285c5d08a07182a27ec50780e1066200f401c803b071a2792054c0a514361b1c6318a0f0ada30544fd803d007202a447b88ff184e20bc8f8859714061234741869713fe080c1c8825e8153029450d8d6f1a82288a052c0a5142602a4140869d007a00fc50f814d090e1ab438c86f9145e1c6c51186d120ba1e143d982731ac2134a37cc7f10fde51bc33444d3a0861a4c34a94c3131a1b9a243c955119620bc0548281007a00e401d8487140636244ff84d304be080c1c183371f36000a269c281014a284c0548df713f636241c889fe890f255446580a9050223741c4838b18fa27fa054ca27015228bc3ce8281007a00ec01f898712fe2e445a586ab0d5a1e4438c87f108360e1a222c79d180a35ba1dcc3f9067a1de49d3866881530ee40548a2287731a741dc838f0726280c0a289fe877311141dc89fe888b00f434e803b17e24d6c0a28a0287730a0401e8039007e1e8c4c38c851a2e2e4413086f90d5a0c245118a1f0e321bdc3c48a0b0a9a1352140c0050502121c01e803b135600fc4168981130e25fc638891317222d2c37c95070d5a28bc3c787910e32287c03787ff142e28ac3de87c10dda1bbc37184d90c0a061c9a183b9070d0a0651184450502282a222c005088a289c511880b1456201451789ab19fa282c50b86430f3a26044c48cad18e2390478b87bd0f8242041619166850311145138039007e1e744c38d1709a612348a38a1e828b08841cf83290da64aec1448281116a50049408053028a332245ac6d3044210345dc486981aa04cc4fd45d18ba21e7a416c4450f571e745134487888a289c1c784868df300f401f92ce890f121c2e8c97f16962372243d12d088b17442228487014a284c34e803d007e1f6440682531446000c38d86ad172226943ee863d0c86285c00985e71d0a37bc51c8629266e30a450f4445888a17464018a2e888b0294509869d088a285c00985e70ba219c43d5933b266e0be471f45d1814a284c1d18c62890f02945098803145e1a7408d8013142e11164068a230c8641cc50540a791ba280a052c0a7142e15cc34e803d007600fc0528a270c7e1744491892712262e443568719143e0104063425d800a1ef43e085fd0c020b0c280818722cd031e9e586e2814b0294053c03b007e01bc51780a7144e192478c40a9807a00fc38d8c0f0d59029e34e801300de28bc0538649015224ac62888cb1346287c70f8a231b2e27ec667841b00de28bc01e803b007e3a9479b8a031926000a054c06f145e192401d803f0b9d029e0538a27007a00fc3688a231ade23d45e28c810d561e3c8c840a78d3a1e6c5cc80a5942e15cc6ee919081473984564407f85460a6c0b9816909d201e203ec6f910162f3c3e68bed09c630dc369850f1ce501ee48484dc80b71a5c23f8bb680b318fc56540578cd24fb2002c44514be001451b83ad00ae213c5334057800a28dc2228a5f00ae595452d405780f601f402c807f00ae016c0518a59014e1c6c5219543105a45b2051c8b5000a28dc2228a5f0d9e26cc52580a314760e9caa1825d128e24e420d8c170fba295c38c8421147e1ae45c1833d07f23cc424380c706d5028e4d98a4b000a28dc2228a5f0146029405489751466550c086838d10d224f2054c9b31496243c53188b5088a297c0548a4f174228fc50ad11d134233fa054c9b3149622d40028a37088a297c36780a50152194c74093ad127a1c646288f6f1f1926ce4878a63000a28dc2228a5f0d9e0eb46318a471366550c2f5893d127628cc45c8c710f7a1bb48f086951a6a28ea4d9c44514be00146628a36921f001451b844514be1b3c4879006928f0294054825d1e0e333a487c005146e11141d68a5e916b299c2228a5f000a322451b489f882a16ec24f849d23e631623bfc1051ab11da67b487ce895705b403c425d8c7e1924782421d84262892002c0050956297a058c6432ac5001610e8a4b0162296c03d807d00b201fc02b805b000a29640528a43129e3544782421d8162296c05380a92a8624fc747876b04ba2e7444c80b114b601ec03e805900fe015c02d800514b2029c05180a92a8624fc747876d0dda290c88784d5091a1a9410e869884bb02c452d807b00fa016403f805700b6001452c80a7015225ac3b580110e36006c53340b1901a00140528d611476290c12e910f2b7e1234808890f1466291c00980e1149e2fbc058925884bb358451d88ff105e01ec03e805900fe015c02d800514b2029c051838b2a250876101825c800b01fc03e807b00b6015c02c8e15043a00143b48a5f014e028c3ce89871d1e32143bf86bb044e0e4c130477f814e02a438c872f0ed6296a222c4450f391da605380a91c6a296caa1893d127e2e74747876d0dda2f24246910e800b22d444f8a5b000a1dfc531821d014e02a44a386950e321bb47658768928f001410e869502062ea437548b5843a093417f88b512de1aea45ac005043a33a244fc7f5043a09348df82ff12dd1fd637b8e78800b09344c68a3b043a00143fa914714b51fd651d824d131a0014101877f14c6087405380a90fea297c83c8bc9208207e437686bb28c61c643a287610ed225a4638911d0f7e28fc1f08d70800b) (ReplayFast.packedGroup 6 0x17f47d98a40965721a44164a67951629cc56c8591158d298e421882c94bf297c54c4591895a08c408683911aba47dc49587910b21297e5798ad515023fe45574a5d951a2a3c5488a95126a2a2252dcaeb15ee29e408689dc8f1b08c43ee89a31ba631446e786a91ec61ab43c7879101da274c5648a750722375c59086a3084e041c5214005800a1e3252bc00522cd22ee0028ffa807300e400288ba894b00e42524a4f800a2dd2525c039000a3912523c039000a3122064c005007203221fbc039000a0fda4bcc03912f1046601c8118948b00e40028b66806b001401c8034948700e40028b3c936f00e400289b6809f00e4002804e8e5b001401c872c948300146f84517800a145a30bc039000a185a0a5c005029528fe0029414947700e46b54a3780724062519c00516ad1bd600286f48b2b00e40028594945f001493b4a2b800a00e489c431380720c4a513c005007234fa511c0050072500a50fc039000a40da50dc039000a4f8a50bc039000a3e0232bc0050072195a509c0052685283e002933c941700e40028eb08af300e42bc4a07800a00e490a4a0380724a6a4ffc039148923f601c88fc93f7001452049b3800a466a4d7c03921e926ae01c909692ab00148304947807242ea493c039000a4352490c039000a4452487c03914b923fe01c800521dd237601c8fd8919300e489548c1807200147ff48218072208240ec0391039205601c8814903300e440c486980722d52432c039000a2ce2425c039000a212a421c00500722482412c039000a2092420c039000a2102045c039000a022a411c005104520fe002884280cb0014032483b800a20fa417c00516b120b6002883a902300e46e447d7807220423d5c039000a3d823c4c005167d1be62568c8a8d970fe46b845d1a582143c44045c98ae6194c6df45b3838e47922d3c33715811496ac58b0a89a71bac2a090da89a30cfc10d8402890f23e46ad445b956a4bec7d944499a3a11167438b4315710b5690c82d4862f077408b8152807720146f5803a85e7311c2f040bd800a00e4467833716863ecc21090592486329429a8fff011602ec45480bc802f103c8d080a7002d0a06402806f07420fe419e8c5d08620a0446081dd003e007416ac0e906d50b1e17982c685030fe480f427387f211220fac1890a49059e01c82f11e2e371a099c0212511031614880a9877e0f140c381ae814f11ac16991a0814b43041ba900c807f1c0427492e4807311144c08c7100721bb40fa87bd145500f60ef8460807304cc01c8a2280770c5c00a40399416029450d8039007e1b148358693091a00f453482d50076153469784d11a1623d45098c81018900ee01d80a514361b14349849d20d6295405387830f0e0a04194845b00f2089490c8b7e807b00f401d80a514361b14349849d20d6295404d8d2f014e0b540b38a0301523bd20b3c20300760b5413989ff043e01e4054c1db02cd029e0528a1b0d8a00ec52a81f5145602a4513939f27163ea45018a070e6e447412989810f42395405342d58406085410d89ff04e6280a0b3d02f02ce068a139c0a904e6289a01ec03b014a286c36286930b4e16cc2d682d520d6080c01e42d5807602a451383890c62280c1cc839b13fe029e16a89fa807b02a451387a1007a25fc4ff8b4b23c2029a140c0a9144e080c0528a1b0d8a4d7c10f8a0313fe09ce1cc803c83eb00ec0528a1b03ea04cc511811b901629543628c37124a1f5c1938f0c807b02a4513803d00720d4a01dc44512fe2d2c01d811b145e00f479b8a0704e627fc1408f4b014d111605487aa85ab029450d86cd0152289c1c78a03044230ea140c27313fe046c51780a9144e00f401d8f37071e281c7a58a0284e702a451383930152289c3cf8039007a261c642825f131232bc4bf8b4b023628bc01d8f3726b60e0c501832d0406281c1fc803900760dbc8ea88688237283c0548a27007a00e401d806f142e15b408d89ff04e6280c1c987a306a626044bf8203184e31c45a585970b360e0c24680d5065a0cdc5038699135e0dbc3768ed9145509ce08d89ff0152289c1cc88dd023627fc0548a2707322fc208dc0a9144e046c501838f0ba104ce0548445144d046e507806f142e15b401c803f14163bfc0528a1b091a3a0a054c0a91415031601d803f0b9e3f443248132815302a4509811b145e031401d803f0c9245746b7411b818a02a4509803b007e01bc50b85730c7e17241408926818b02a450980a5143600ec01f8a23089e28ac0628a2f00de49bc50b85730c7e172449183a319f2280c88e8a06818b02a450980c5014a286c51186cb0c92365c4fd80a91426029450d803d007e38d47528a02818b03144fd80a514360ebc6a08a230aba046a0fac6ff143d04ce16a8a2e8237029450d86c7141e02a450990071b4e28ac5f28a2e818b02a40528a1b024603141c4811a818b048c50780a91426029450d80c514060e8c08dc5f118d103162b5803900760384099886519024642054c0c5142e02a41c480a514361b1c08d8a03065e07d451788dd1192390413987b1101a288c6c98a0a83eb006c50f411b874602a2062c0a90746029450d86c7018a28ac054838914062374461911d000639dc5d083450686046c0fa427381520e240528a1b0d8e00f401c803b0bce17ac3d68a0f13f627940708c651405)))) (q (q (ReplayFast.packedGroup 6 0x14c144966506463a0c8f086db16490d062c5880302220d04327864d01fe2b6c565880d15f61574001880915fe275c5478453148a210c4328995132e263c4cc890312323a3c5ff8e410d06117c34f882d07d6060c791445f8aba1bbc248849309bd114e8a68e17233d0d062c58acb0006203457d88030222400c5fc418f8b16200c7f18ae9101203fc56d880d15f62bfc565834117f21b1c64e411d8006162c4048aff10060444552911d1342047467f8ae8823b0474552800308a6162c401818f0221114e2c5880915fe03fc718899511722b6c5c6845e823b162c40181110daa063a07fc58b1012200c088880d023a1b5436387a906822be40ed800301fe002c55241db8afe1b1c5c1890525b21274822819f0172323a07fc58b101a200c08e86c7075229dc08886d515f6000c547839101fd04762c5880d1006044476484530f5a179c5748341023a0e9c95d80f11706000c7258f730842128c441411d88a6179c5748aa503b6000c08e8af883b7162c40181111012285457f411d8b16203440184530bce0d043ac85c10f5a3b240298b61154a19b45748a7702221e64482832d023a12741c6869323fe2ea468784a309764cb400a841b02d2076c0e747598b16203440184530bce0d040888fa1031e41042d2915888a7162c4018111239a1edc1d1844708a6063c57c9159129203c2386c98d1d7d162e63f8a8f13ca2b2c3868af70eb22be4036801b15d212b42c58231154a2504503d3a30dc6150433749418c7a015438c87471282302c97090b516e11d664f285c315f11c3638689e484db1b1c13686c70ba62fec63f8ef720fe344c7158edf0eb241022c5cacb13ca31fc5478af704622be403685c3003618f45748ff9095a29dc9b78adb16e2162c4a0848d0e3249ec53049e5940e2bec36887b3075e29dc5f38aa518ca2bdc63f8a8f0f362b2c4f28ff920862ba2503cc6515ee044463f8a8f0f36275c56589e5206629dc68a83a318be2ba47f184ad1f5e281c47a4d158f362794819879b18fe1d6c5528a8f14ee0e5c6328af704620d0456589e52086323c6a9855d091a36e24f2c9e51a2a2bda4f2cacb15fa044463f8a8f0d3a347453b89e5074635840488afb1a5628941c88b83000603fe19b842101fd34ae53b8a8f16e216445744d1d82220ebc80887b316e22ba43688fe31cfe2bea4f2cafd18fe35a457e8c7f121b2b2c5478aa507160cbc118869d022229dc714890d1ff2012c4f2820315d204140078d1d0c7a1794a248af900da41744828d2989722c9a68ed07315f2417457d4d1595fa319663f86c718ca094c0018c7f02221b1c632920307120ebc53b8aa51a2a410c5748fe31c963e841138ea526b6128c6e98ff5134637b268acc7f0d8e319490183af1aca003c30a89049a271b1c7d086bf0cd234a259fd029167d343e5fb834499fb0cf492e4cf1813a02643374ce9961e33263ff8bec998b3ab451684312c6e32d62a085451025325e61b90d098e731cc34a4097a9c2127c04b4c939226248a5accc372855046e384811a909f0eb44274229845208b45ac4b9588e213fc4148b9498d70e8c6354c8b8afa2f7c4254c7d9f66424482c4c6980ca23aa62ccb69075317b41d4812097df2fbc26e4c53a45e19ca627c8e10ff6113c5f88d8f2745313607885ba989715fc8bd4c4980ee3b4a623c10319e1048607b8121258a03c2621c09d0132566a61dc7c72b762d2260dc7d505b63c32304c60915dd20ae2ae882b1ae9303e04e87991dbe518a602c10d1fd23982601c5e900ad2fce24e834497e319bc00a950b0fe52fbe4818864977312f482a43a581ee0e94110836c8b8317040784b5b893e2d6a1d3ce1300a60e9c8cc45c1847e1702154c07305520b3c5dc43a784424ac41d38e830b620db25f4cf350e592f9607c941f00f12f3e97286988397072c6984bcda4322ef25cac4ff092d2e0638c86e516ff00445874b5b8e161a6a462c20b07da49822c7d49d161d050e0a1813b0b710b362c08905059a163c5a98a0905364cda166c49d00422dfc21781770132407419e82cd1702312a166c8c516b60b325c0c0210132160499b82a714d648bc273938a96ff05dc04c858100ce2dfc99b8c4b14d62e042dd890509ce13cc03c82a7033a48ba5c0c581100d2dfe2c088070b02019c0bb842f23ce0cf446286d5059b0aac34c82d905992df61c78c4296eb30fc0bc862096cf20443f04b658c9a243a444c5a7111125e6578934b0c7e01bc57e427d9fca09f454b48598b022e02295c21b23a911de3c8897f16960e4c02788fd1e6a212a072c38d065e268c4d089a71ba631c47208b2117621f0450184271e6a08e46eb40338b2617b453889bb0066248c6288c71127a268c3e08bb112f100ce19784770ae60a3c0198fd1174e03944d089a718e239047a48bb1210242fa072c10f065e333c178816706ea212c45c8859103207a48ef835907de03920b3c93d02cd11de2b98ffd125222ac214892312762684730816680f7244c63887bd0f8218042fe86f10dde061c23b852b00ca01ea5acc81910952d5e6388913262d2d56551857315492cfe69586d51c712cf63178f0d186e1c543e74b3995462a7c2c88a6c82af055c00147e9978a2d2c3f44b3384be098415c8312936f08c40258391123222646e7825f04c23d8c15c89b6948324c44ca89a30c02) (ReplayFast.packedGroup 6 0x1a436882950bd6389a14acad503b62a6458480690da22a044068be720862abc1188ae5065e320c101905d1621076eb2a806995aa2c5c034829503b60e5c58f84431742552c00186c7171a014c9f98ae50f36321c22f83ad08762d8415285db13461f7c5bf81031701176e5408aaf071a22e46e9954521863f82221cad5162e01a414a86c703b62e34540839715ca03fc0a6893d190e117c48c91f1155d0a561cb8b1f1612004c75b907283b71b1c8b58b1715aa2a644b98a810096076c7478d1727be135c251848d1fea2f2438c926483b72c5c034839715aa24fc0a68ba1072e3a54a2f414d9d6e2fe2034cad50bce47342bf806918c63b241d18799029a130c1a2849d018105366318389072e2a642bf85e7163e000c0ab908f0bb6128c9ef88f5182e2d2c63e40698d8e0e5c2bf85e7162205340ed849d093e01a414a877a83b71b1c1cb81db1622179c8e6857f163e2864443949483b70e5c588857f0f320d1424e86c70bce076c081884685f70bec4b74397909e26f41cb880113822eac63b926f1b1a110c4b649c18ba627041cb8801161227ce3d983af14bd26f63688397937a0e5a4f2d1b108c926f640183af137a480c58449bd80de03fc9b78ae515aa200c58b90110eaa2bca1cbca81162e213c54c8ad500de03fc1cb8aaf137a27921cbcad51502213c54c8b1700de03fc1cb89e59612344457989c180362c421cbc84f15320e5c1a4880300de03fc36389c104da2b946b287790c2a3a345db820313e527064278a9915aa25cc4de86c700de03fc4e08af31f424104246936f150241b473188f493831b1c4019042937b1b1c2e945f394fa2bbc55585f31cc1258e2c48b8292831204349492d867e4c42080c0130d8e4f4c5d091e125463a0c9d49219093618ec080490d98fe094a439c6c7170602b239ec0ef0b09130e03386c7229103be31e85c31fc603bc2c08103168e130c39e92e50f32000c275921910e6094a0aace352cad03be31e85c31fc62e84009815501de1b1ca3541558c7a170c7f187bb121a48640aa490d8026310498181030d8e37f434949039c7a4f02440c0db01c62caa42cc53d15d51616576853d8c9218fc088806f01fd130e5d085810b0a1e62222c435019d013e02787a285271bfc05f840f082a1f520f6c3a1052506b658e8ad716162a0c54d8231276d02fe9b68c79088a02fc1ff81ed110231e49b68255205206b422280bf07fe07b43ce897f182e262472088591e1a0abc261829b0f8e261c747853d15962bdc2ae871b0ed60c2460d82c9043e1b6229ece991205130e4f18ad114fa2c1429e8afb098642045d691c11a0a1c9c5314859817e0ffc86841ed8b02189caef817123de2dcc42c40bf98f24db422281ed11021e744bf8c17017e2afc4b18afa817f07b405f488191022c52481cacd0e363a1a222c25518f22c640f680bf0dfe4db463c93511e1a18bc14d84450db20b223b9c82f0b29111610f8b5883db4db43b941ad84aa4db463c824f03da111458e8ad716162bd43ce898712fe345c6408e65240a123458089bd0b02189c07a8b49035a57ac66641ed83da2bba222cc79049e4db4222871b12062b4c74382c917322b2a481c90326da3804578893505922e6457e490384aa4db47f1877397320b22222d36d160e2b34a1d8de281d74db463c86ff0592434436c83e1186e127c878820325ca085427480f10b760354075840106b902fe2228903017e095463c840113fa093c7f18de2888b09549b68b1d293e02fe746825526da31e42228b1d15ae2c045628ab12996378c4bf8fe3049e2a0c3b980d7020e05842bd80be8ee72b5c2ae8b1d299626247208683130e345c4c088171602378c3208ab10ee60494094835909ae080c14b444598f2240c3cf897f182e1a24222871b1ac5240e9b6888195a62bf49188b068ee72c744f78ad71602532c5858de3130225fc7b6864516961e241c144c3962a2bec7438b18852b454c26185470dc5093e2bf902904aa4db42f48c3b052a3c3431786270f92220412794a52926094ca5f8ab30ee6378a440c29b2a2a150c8a984ef18a63a1214ad0290afe30ec12a87d50b6e4d441f080d5049e094c496424f8afe093c3ea85b50b6e30dc24c850d01d61ba40ff8798849f093c786862f05320a5467780ea8b8f12e479f4295875615fc18b8cef269a150c14a8015149a177a127c6270b8e093caef84eb186d1eb620782d70fa90b2637f966f0d26127c24e8c37199a150c86882c91e190a663178f0d0c4e0a64440424b8496579439a86e48f534844337475981fe1e7457e43b98746200c62e8779077216cc93d458b8c7a170a1a0c72110c9080620d818f945a2be208ec6ed133d03fe08e83411e962a9436a858b101203fc56d880d15f62bfc401811113ae063c1008b8d14ee38a43cc832d071a2cd41f783ed138224f44ca89a3175a465c04184df905a4c4c4214341823a162c07f8803031e1d6426f834115f1137e26f858b101a063c30a811d068a08043cc475989be162c406818f0c2a04741d187ad040254ea26fc58b100603fc08e8af709be0e8c1d7890c89bf047407f858b10122bfc4068afb10062b2c57b8af90aba044438d8ecf0dda063c1a08201121a241421e85eb0ef6305221ec4851a510d0621e809123b904762c5811d031e0d0422fc3a3101a202436a8221171a)) (q (ReplayFast.packedGroup 6 0x1ecc5418b1d072a380a3d9ccd315fa29dc55c877b88421d7e1ca8dd68eab1d243344751865e47223a5c3110d7f022c459467590a22c22330cc270f1e2b7c2cb859b055a124c44086871605163646282310d7d0ce62bb878886072ca448241c9a9620722168c37106d2163490c429d8dde2c32124c6c70cc1091e1238249053a0c0c798409185a2024419c810104e7006c58640fba3ba0a8c9c786e506060922048c273067203ec999810123a20242252c02d0052167a19cc33901f6040425285d300de03fc13982d10cea1b5437c8acf0eaa2c0a37cc8030b86010450391e50fda07740fe433981f6040416883390ce9129625280fa8ceb164c011867485a3040440080fb0b260b440d386d1114d1afe189826081f71afc07d810100362aa235fc0fb020201bc07f880323a2006c42784ed0d7e29ec53291f10006309c218893b161a4c747ab46bf85a203ea30fc80108733bf46f5866908710b4600c810081f70b4408086bf01f60ce64e9827315d61cf4080806f01fe15b4401884f15922bb45468bf90082170c118893d1276281c6e7807b0e321ab207dc2d104e61cf4080806f01fe15b407d89db06722b345fc893d1276314403d90de86731afc08040fb8c3e0b4439e810100de03fc07d86f900520ce207dc10101f61afe01186d11b5d03ee091810100de03fc4e5856d01f6309c638891325de165c61291970bfa11c4634849481f715b4491893b01f6166c48c86a1932a3c5c61295ee81f724ec49180e32bde0fb407d461f84e6040403780ff154e270c54f8339a40a1d54527892285a309cc39e810100de03fc2b6861f05a22a9c4e18aa31b4a0434491892b184e244c465859b0b2e17f406c847109fe213c5428591072208c451b833907050b4630f873d020201bc07f91f1122a247c64088bf10060b442768a65000649ec3bc91e51b4a27c41f090b3245e2bb439882c68c3f29d41398a790b261cf408085f114e2069c6be8ca0894b04042c9867484e709cc2c9810110063592168c84f020109ce080880304e61d2c3a6926a84e7200c7618ef70cd10066401801883fb0ebc234846505a2496a0d8cdf917f103ee2b687c1132a263c4cc891911c639042cb85fd17a603ec5fc8471202d061686f8c8d19823a020b1c9a71c822fe456484a5153d055654f80e114e104062c9816301fe2e84001801302aa164c0b180ff030e2e8400180130d8e044400881011a0e1a82080c59302c603fc0c380111742000c08896630222061439e863d0b26058c07f81870022004c36387bb27a62e840018101247e18547b984a11a3212fc27d861f2afe005416e8b430c9e19344d08c710f7a1f048ca82c31c2906162c9816301fe061c00880130d8e2e8400181110f7606147db85d7134626841f083e7123231c455487bd0202225468383a306d6023e246808e830f07f400941859f66515498741638222058c4d08c710f7a190c2b689130bfa14043e082c30c02061c4d38e41030a00b4238806511d61d7c24a418582c6268c48c910082c70444321856d0bf2164c35f816324b2165c06a848d030a3aa46b08d03075e4c6a0c2c1110fba1c64ab1868900821a4c34c86e50daa26341d1827282c71afc2b681630dda1d420b1c1110c860bc43ee87e10ada1ef47d2898f0a5e238c30081b110ca328c7d9859b016f02dc0c281628d7f0444321856d122a246447189950f7a1afc3e0475f97f2097235fc2c30c02061c37685fd0a0213643f087dd05e206c438c852f0dc63852325c0131d2a004c5d086cf0c961b6c3cc92191206282235bd2c70d721afc1a181fb0e321d0c6938ec11ae117ae39e8fb283fb2e840818c4729862f22048c593100654942f890110746480c2c9801301fe006c048891917b607f2048c3b9000640441d1875b2406164c00987bb0c6626543e083e1012107f63ad80110b26004c07f8b0314f62b3c4db8a9281230e8c90187b3012228942f5953d06d2163434781fd0446483cacc8fdf1f9a01e404d94490aca1a3428f45eb8746480c00980ff243216341b881fd044607442ed81110bd610cc21a95e127ad17ae3f8925b08c5176e3218e571f6516369618073235d157e0b983d888e7268448989a31232166c0c286008887455467f43978e4608b46eb42958d6e210c2af41f99d66024a0edcda120b10536487868080d301a41cb814d161207e414a9655101a2f9c4f9414d88862a6436381db01fe01a4579814d17ce33946cb8aaf1f4238dc5408227180905360348af315aa0e5c0ed80ff029a2c7a221c39703b603fc58f806915e62b54b2a814d962e0534152c93d1272314460b8f8d175e48320edc1db072e0a9458481f91d922a040298069288216045798b1f021a110c1d383ad16c22abc2398ac31cee0b341a284510b19110e1528b0903b607e47648a810b0201a45798397163e2a641c8844307462e0c95d80032a963dcc19b8e7088870e5c0fc80691f424104a2f849d0ebd0a960ed81f91d9201a41cb82952caa2f9c52f429592662c5a0fcc069072e1b443638d6d162d076e00986c717420e5c5728b1f00d22bcc67281db155e48fcaa58e6d09463dcc8f086db0201076e034839728822e845728003066201a45798397163e27ac4088cfe80d301a436881db052a38d4152800f1d8a18542f38bb72b1a07e43cc42a580d20a542f58ec4852b) (q (ReplayFast.packedGroup 6 0x21943728ca305160efc054818b20b20e54487421d873e2e0c10e8cf483eb2be41098afb0532095420780ff15fa2a3c1c987a712fe2d2c60b869d16024344268841503ea44d4512833d248a337c55c41f595b603fc57e87a7131239044bf8c811302309c5808ae916e23f8c6d18cb11b3a378c0fa867c853309545808af904262bec20780ff15fa275c57b871b05322a3c1c982310f4e26044c3897f184e2e445a587e921a237647b186ad084e10543c7847b0d462b6c700859b13f602d440a429995f2084c57d825516022bdc38d80ff15fa3d2c224425595f2001e3ff80068077201401d8ef90cd100ee4029297007508fe10d89c88427103c7ca41fb944a0a8c87640eb95f20076075825501fe2bf457f808f0f422bfc075801d08622ae44bf8b4b1302023c07f8afd003a106c0fd8af7223a0cdc552947f07020cfc10d8a8f12ce36ec72540eb803a106c0fd8af701fe2bf458080eb0546084c57f808f183a2bec4db897f182e1f7c38c86f70dc9084e580801d0836084c4bf8c1726f2008448280ea842703fc57e82130f4503ae0758ab8803b08fc0fd8af7003a110455c84d3154a0cfc10d896715d20a6429f8e2115f50a6637f82988a7f03fc57e8aff011e1fb43d08699130e123468b8e651595134e07f8afd04aa2bfc04791208883008407f8afd0546252428983e1032647fc59285d1093e2ca42208698803b07ec01080ff15fa03ac55c8f310546252428983e1032600748ff8b25133a174403b8b291f96110666c8aa481d72c040fd844115fe066407582998532086ca9b849f21e103ae580844115fe07ec0cc8299076a03fc57e80eb1549110607f8afd011e30e404780ff15fa07ec57b89d718e24474552879f12fe305c5a58c2f1c223e9c42189b315f61bdc6118205151d08fe11f829f9292144c0e38193003908fe11f871903f62bdc55c829f15f60d0c35a875515d2110412a8afe8883069407f8afd13ae023c3d08981130e25fc6388b911696320430b89b2868715244ce8672853f2ae438c863d004245043988b010cda1f742bf89a118f22bfc88e9429154908fe01084d303fe0a7c0fb8f310c7a07ec57b823f0a821b8c1a1866915d209543768ab901fe2bf457f808f1c6649241f08aa506d20e841cf8a7712b22a3a11fc02109a607fc11f834392ce19b211fc02109a607dc11f86e324fe1a6211fc0ff15fa1bb412a8aff011e380a0fdc02106861d0411f8f6709a607ec14f925f295e19a4260423f86861d040108b6108360d0c3a080ff15fa3ab429f87970afe08fc2518763176605f455c86ed112e2bfc0479249088e110448b91fb1549225e12a83428ec700848d2423f868603fc57e925f044e08fc54783930f4e25fc5a58fe10ec62ae229fc7410f324dc40ff853f112d0d0e34e802101fe2bf4580834308362e0457f808f0f4225fc60b87e1216224145b98ab897030d0c20d80ff15fa2c0401082130f4225fc60b8b81120a2ae45c68b8e9703333c10b421381fe084c57e4343960203fc57e8b8115fe0d0c109c39507260e3c53b8a8f154a103c10981ec86872c045c08aff01fe0d0c55c8afd171a1e844bf8b8f81fe2bf460b8b4b19fe02845748217044e23e444b8798971b03fc57e8b010e3242a21a1c3430546498a5c0c0ff15fa1a7404787a116e6260455c8c711b6225225b9c3370842023c07f8afd13ae420c5c787a10c9e19344bf8c171696490c5228a2696c3134c0e681fb295e16a23b1c74108623cc22a9c5530e3a1d8a5a3d3ef0bb92cae026881510692ca695e849f0d32086c1b38c4c8e5320943944b25aa22150a182c305039a152400a4a6581fe0e3c57e44e5865e490a255cab9223a26044db407f85420a6c03f801509ca439c2554a6181fe21bc57e49b7811e26da52fc42d197129363778a62942b106c2188fe1157128260b683d8940f051454749f381fe2bf404787a1195a275c3d647598f422624657813718e9023e07f8afd011e0e4c547408f93e227cc56d82210eb226046138c710f821ef41f086ed2802023c34c49f381fe27c457e8395074a29da4f8c0ff15fa0e3c55249c181fe399c57e49bd831a28ba47fc687103111e657b8981102e31c41978c0701fe2bf4580897f182e2d2c197924310de26046388f49184e275c23c8237137a434c47f49bd960225fc60b8e1088f3275c07f8afd160225fc60b8b4b065e490c437898118e23d244c38b91184e4d6c3f58843108220b443184790f7a434c2838eb9022526de07f87a115f925be1a195d892db0244034493385fe0a9a48bc5810ad2085c3d0897f19021732142c39f0509240e397878691eb0b34504834502f20f7c90888c985420052453ccad1c0a059a428c9670ff21b941e7857f0dca1b8cb0b81ff1472127406585e4908f4864095480197e6245a3f6c6ed23fe38cc07c91f88f672374341476f858e0f6a0b7c76f02dd1666228859906890c662db85b501ea127c18c47ad927a26544d18f170cf21ef43e088c90a0a284a3bdcb1b1b5a2a020b7c4f3260626e4526847f02de00523afc50714ad1b6e512890485130e7485642859e9608848f093070d2e1bb428d8797065a4864a8b849d2586120423f80d501fa014c9539665050a0a2431087ad0d72089c19493a90e321d0436d877b0f664afc5718a730ebe2b9a3bdca8116362b0c3bd8b1e8f67) (ReplayFast.packedGroup 6 0x2c04290832f071e1e844c0897f184e305c5a58d5906fe08e46d9864f141e212c4308b6d1a8a044a0fdcaf9017e03fc57e844d15f607ec57f82f7067e0ffc0468aa500d625245808a251c022c0456d80ff15fa1e744bf8b4b1302309c34e89d70c7a193c32689050dfe11b421e8b6d0bca04141c782e288f34ba440583ff176a02bc7ca88b7178626b2226c1fb15fe113419f42f783f62bfc19f82f7089b0ffc7ca8af885ef2be417b8afa88930ffc3ff84310ef21fc45b791e485ef07ec57f833f07fe0bdc6648b0088831aa43568685096501ae3ff8dc12cb601aa1a9c08d13e10cfe0fd8aff067e1ffc12a8af90dfe2fb461b8ba50a322f3a19fcacb011a03fc57e8ab904a6093458080bf03f62bfc3ce8af9130e25fcb358e8f182e1b4c7d38c2f1c222bec045871b0aba22cc80440bf83f62bfc34e808d017e2be214cc7ff167a09563ff88f083f7023455284ab05322c0419f864f01fe07ec57d825515b626dc4bf8c17159638440468aa5130231c47a489891c82261c5c88c85011e2bf47c383530fbe106c2208a8f0da62be400ec01d0dee451c24e849f068a2c940b691da888308c42c686ad099a012c1f8c90f0d050d4e0468aa5065e03fc57e87190fb651fc57c8a8f0dee0ca4369807180e21b8a19fc299136e25fc60b8acb160238440468aa5130231c47a489891c822d2c40b808f13ae0bc48408a61065e2194603882e85c71e249ad429983f62bec2188805230a2be212ac33f01fe2bf40468aa5011e1e844c08c2718e209542c981fb15f6275c3e083ed05320b8c5b8433f81fe2bf404787a1130231c461381fb15f61ef428393fb05c700ec07f8afd011e1e8434e808d08f22a920fdc0ff15fa0234552808f0f3e26046138c7103f62b6c12a92ef131239044c38b9113ae1ef48cb8c25105e20b4134829905af3d8c4d54299984e24a42cd86870d0a2202134c71d0b2909561a587c083f707ec0468aa501fe2bf4047879f130231c461289891c823d2438e89d713821bbc3b941fb83f6093407f8afd011a2a94047879f12fe2d2c4c38b911d1e2604638907504b630947a4825484b7156c4a84255811e275c51982e105c6386a0fdc3b5151e03fc57e808d154a023c3cf897f1696261c5c88981102e275c1978231118a0dfc1c18af9036a00743d58f6319221a142918a1b0dda1bbc41d8819016602d424e91a283eb1e443518107142d018e16188d512ae0fc403186f2811b09a40fa8aff01fe2bf404787a1130231c457c81fb0f7a1bb404685690f2e0a6456d934f1b5233ec06a848d26320daa046c1f515fe03fc57e808f0f42260463881fb15f6095455c8af904d22bdc3de86ed12fe305c8528b01184e1e6490c808d15b64d3c12d86990d2a12342d086d901aa500212dc6ed01fe4b9411086d91281023690c8af904d22bdc0fa8aff01fe2bf404787a1130e321424e82f9179e1a6427784e904060d7c1b283610442023403c85bb151e066c11890a704b509565c183f903ea2bfc07f8afd011e1e844bf8c8115f215a414c8adb04aa36a45d380d5181a2ba214cc01d01e109562b483f9067a09a457b81f515fe03fc57e808f0f4226247208987190a275c56d8da901aa0dbc1b5820307420e7c53b8a8f01be08c412d8353061a0c3c09687b283f72be414c8b0105ae0cfc55c83f903f61ccc52f894923b907ee14c8b0103ea2bfc07f8afd011e0cfc55c82d715f2110412a923d03f5095614c8b01067e0952220c3f915f2297c4a48cfd168a0a8403f902102d23f0219fc26915ee07d457f80ff15fa023c3d0897f1696081450342d7960207d457f834905ad0a661348af703ea2bfc07f8afd011e1e844bf8b4b15f2275c9b18731100a00ec55c87f10fde2ba419b841b011a18f418d8521147d09a657c826915f61cbc14c89d5100a27149d19020853307d457f834916020a6416bcfe313e50a6657c81f515fe2c0434e8b73157209a457d80ff15fa023c3d0898118e2252c39792070dca1b8c151810b048a389436142698d3a07d457f80ff15fa023c3d0898118e20d244eb826915b60a645808e0316e6465c63a8ab914260cf43cc818d0ad236a214cc1f515fe03fc57e808f0f422624720897f16962be414c8227142a3d9c31e909a853307d457f80ff15fa023c3d08981184e09a456d8299172603545b88ae915f21d049a7897f1902497c35d84a3121627442e6863d020a0e847b38ead0bde4ebc22695f4853307d457c8aff01fe2bf404787a1131239044bf8b4b15962fe431e8f67086a2854219822711f20052134caf903ea2bfc07f8afd011e1e844c48e4112fe2d2c4c38c85130231c44eb8593003a03c414c87990e820cb490c833d08da127455c89b304d216fc9f393cd097a2b2c53b8227142a0e0c7b381070c7a19a44298869195655ec4948129151e07a412f426995f200740788799067a4864196874103ea2bfc07f8afd011e1e844bf8b4b05ae204c92f86b909d2089c9cf8a1507063d9c7258cf103da09a476f42d78e82121425d86eb13263ef465d8cf1215d0a6657c801d01e21a740fa8aff16022dcc12acb83157107d612a8af904262bec07f8afd03ea3f8c10ecde3159507d612a80ff15fa2be41098afb053207d416b879d131239044bf8b4b182e26044678b0115962fe42ae864f0c9a1a0c10e8ab90892467c19b84210e32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf24ac88719022219b47f1813b0346074466340338066277209dc5ad0336343c0e785470ec104e62bf8139120a15fc2f3849d143104e62bf89050afe019c09c813b00f20bdc16985e700823e8c24c84e9067a343c2e39591253e4d2425e8015022e2eec3aa81c1068650cc02a928e85a7030c7d184e92a0504ee09c857f00ce179c155829b027616d477883d302870d14240951482770aac2bf85e7027204ec203829b00ee050c8f3834516a618e20a1c2ab0afe179c09c813b080e0a6c03b806707960f3c31c413b85360f5c1ed83452a2a2d4c24282f2827315fc2f3804105560f3436e939b170624141ed830500f22d24169813b08f616e40408c490c1a2eec0a1813888f7179c2bf847f0bba1834624413b8bce15fc2da8ef108fe02042f0813b02710c160399235070901061558f3101e20c1423c847b068a01042f384aa879b14741e644bb8cda073a020c30508f60f541a2833d05563cc423c82a101e249ec33684ab0bda033425d85b12692065c0e7801509de1b8c0208d0e897711ec1558f3101e20c1414d8479068a12ac2f680cd24f619b41ea82a1099a16ec25d86e309d213bc03c91370ec112ee1558f3101e213342dd847b060a0a6c23c8345095617b4066927b0cda0f5415086df0a3a343c03c819b039e0054020c4bb008113365f9847a89574db424e85b5143a147428786e288f70aac7988982806704340198a6c88f30a8414d82cd27324cdc00a854124222dd41ea9314860b0aac7988305079e1e541a243cf9f4605e41ef430585563cc418283cf07a73e8c06183de879f0f3c18282ab1e6203c419e83450dd612042da85ed2692020472443cf855648d41e886e5169218e2182c3cf060a0f4628e850f0dcd0c1615583cf246a0c121e7c2ab1e6203c440385ba860b0aac79880f1120a4bdc24e86390b750aae15583d113060aac1e88fa307a6019c2c0875d00ea150c52f83050e860102182c0670afe10c42c08111055602fc2b4815b176613647f18607122626842e242ab860a0a8c15590ed14bd0aae15583051f8a0a8c00e86ed16c601a421883fd02222d7c38c904c86a7194c55143358ff6409a182c0f1120a10c4088936d00d2297c155801d1f4613bc1e786eb0dd21c6445e42f78bce35da155c58100ce160452f8dc309e24cdc31183052aa509be95e896084cf01a40488ade84cb23ec03c421d9c9a2b82100c5b51a3e16ea0fdc003158107860888b1c839b16ec44f849f0d2254da0c7c71d20a1046e9a287bc81ff32a419b80bd00122302075d34d18c102fe07580f0811f1f54372829b1e19023619a8818803b2be40c780bf15ee00740468aa502362bfc07f8afd011e1e844c0911d1572042c6388f4916022624720897f1696305c4eb8e050f7a1f0404182c3105e1394432418f817e2bdc00e808d154a046c57f80ff15fa023c3d08981223a2ae4085818f15f61cbc63884fb0f7a1bb436281e0831f046c57f80ff15fa023c3d0898118e2465c0c78b010c9e046c57f808d154a03fc57e808f0f4226046388c2512fe305c9298f4913ae137a0c7c11b15fe03fc57e808f0f422c044bf8c171bfe03fc08d8aff15fa023c3d0897f182e2c04178808d154a26046388c251e92262472089d711ba19e2085c4311ecd007607f811b15fe023c05f8af7011a2a9457e863d003a2c043d08981131244747208ab919f2427200ec63d02362bfc0468aa5003a45bc55c401d8c7a03fc57e820115f202fc57b86c5031e07340e3808d0dee144c00e872f0dc6530c08582ab0d35063e0fd86730a92063c05f8af7097e18f407f821d15f907ee05f8af7031e18f407f811b15fe2bf40468aa50cd21d34ae68a8f1596448c55c8cf91bc62bea0c7c0ff02362bfc0478afd011a2a943368cf123ca19bc3d08981223a2ae42188545017e2bdc9fa829f15f1046e05f8af703f6063c5748ebb16020bdc07f8afd011a2a941a981cd14ca11ec8418ab904ca046c23c42658d9207040e6809b1d760ffc1378345097a4f3caa3966f04ca099c230447b83f60d4c05f8af7031e2ba475d82f701fe2bf4046825315720ffc917898d22c208021a9c0bf15ee07ec0c78ae91d760bdc07f8afd0ce612fc2a4821d88fa080610e8afa831f07ec05f8af70b7e19b43ff8201017e2bdc0fd85bf0cda1ffc0c780bf15ee16fc33680ff15fa0234552838f0f4225fc5a5832f06fe089c21a866f0a8a497c57c41fb83f62ba405f8af705c62c0407f8afd011a2a941c787a112fe305c23d905706a511ee23d8afa890f06241ab447b85ee03fc10e8afc889b237445d868086a702fc57b82e3160203fc57e808d154a0e3c17b9083157231e423c41fb817e2bdc1718b0105ee03fc57e8353210607ec55c433f88ca118440582c685ef0d4c07f8afd011a2a9405f8af70c7a1e844bf8b4b182e260446782e316021934327832f05ee2ae4005842101424164921824d10ca212c6518893245a02a217bc0bf15ee18f41718fe303f707ec57c42e38ffe4a54665927883f70ffc05f8af701fe2bf40468aa5065e0e3c0fd82f7097e12f417142f7929228941c785dd0bca04143d0897f16964d6c11386c3090e070c08b83db05361b749a88f0d0bed0b8e4a4834507b20f5c0b982a1204107ee20d8a5f1dd623e205fc0ff15fa023455289d7067e02fc56d82f70b7e07ec20d843114be) (ReplayFast.packedGroup 6 0x465441d87c10af218041dd8f6d143d08062f3857f074618c407c88871c7d072e31e864310e600720e0c08715920444635819c834f1934522419d810e2b2454f819d18c6009400186d5001506760128003153e06744048069223a2684461808715920e2463e419d804a000c54f80871592317c0b2c3ad0015021e29e80250006021c9b7909f022201a421087e1134244741d48a9e810f021c0128003066e14f43cd8a8914e204341c88165003a15cc7e88dbf12560784465880316f60e0c20d8231159a28b45674165804a06740014087804a000c19b853d2caa29c456889cb021a069c00e806f1a1a044403484210fc2220c4d189a11ba6314463888cf1e6e172c2bb85751366465443888ed147608dc0f584b5078a021c0b241a7804a000c7e88c511346213c67f8110833b01bc0ed8110832f03bc575416f8c2a45ca0a3ca1f0c05050e037801c822b17740e585e0820313cc2c08a6b02dd03ee0128d6881df0104077801b109e2a32077c04115da179c76683ad15250106020863d01de200c5768231004a000c19b85e717764e34600810509460e0c0d388c700224512077c58b00830104118824d004a000c9b6880326de006c0348a7515920e4407787310fe2106c94188c3223a358455140ef80962bbc5fc855d127a24ec44c8b9d1c46097c83686ed21990106020829900d101ee88e88c280832bb4020936f14f501062f38231004a000c09183912a4a2aa4060911d1aa6230c08a403380963b1a012c04102022bb40198041152600940208b0301de01a4048804115be03ec4068041206629ec03d80411ff22b3a07dc14301de01a40208101004a0674088873d2ac64fac4d340ef806601ec19781010082113c0a3880906021f2c008801d02223f8c20d87e51346269c48c8dd318a2390457685731ea629ec76d9033030a2b7a019c19700f60d240808041239a17b402980ef075a59540ce81110066160416686d50876019c99b94d9266e26e407d82ee81df47342f683ad1012561c1d88f9c80f701ec0208d61155101ee020807b076e2aa203dc0ef1f3608840348091033a070403d8581170507060208101004a01a439e81112ac6269c72080910022408c65f8a5d0f1a296a0ddc1f70e7d067608080250082200c21891ea828701045864101828604040cbc0d120a625b2080c143008204040cb8143174200740208011033a024403483b70d7a1f2c088841b0c864c843f2419d828601ea080c44f0c3e01a40808ade832f53ac0a1804104cd050e2bf85e70286008424e92d91432065c0dd819d187a3e720ddc077079a31620cec025008218e41d78e3e832f179c0a1857f093a16e450c8b832691050e2bf890481df010455440bf98e63e846218244804b1b1c05f80ef004a130c078857f0376090c820849f0b4a1ec43db938b088e2e1a09cc0830e5103ee04087a881df0edc03480bf067a010451483b9074604446a080111cee007482686ed0d8e3bd2012c0bf004a4ac42f386cf0b822e0a012c6cf017e25d40209397075a59546448c63004a044402985c127a610ec0198e770b3210da019c04100d21cf4008801d00662bb2066caed1cc229ea05fc07b012201a41db80bf2922202452f86c71aca303c3dc800e817f01ec048939700d101ee0208ade80db202488680688083033434e80bf00d2024402080d100da03bc088807b0e321c6c372936515c20a6c6b0822520b903be066869d017e01a4048804101a22e8400d936316e21be4533407b817e01a4048804101a20334a21869d1516273c5d0801d25f61f744d189a118a2373c09c80ef0da21ab46ec8ae10f1e01ea077c0bf00d2024402080d1019a1a7403680fb22d603bc00780668273024497d8b712b6503be05f80690122010406880cd0d3a01b43498695144a03ec3cc81430449033605f8069012201040688ba1003a2b74066811125f61b1c35b80ef0e321d0c82685d714be1bb41f08949179211fc36d949a81df1b1c72e87d305f6454c37540cd8e8249ea05fc6ff1f39011617d8efb07b501069b682ab008a03c428985811292056c1f0829f017e15a409c804100d203bc2e18111032e033496041978dda33442e240cd822203bc38c84d9032e181a022c905019a0aac7d183d5008a1ba4240819d246a42320cec0cd1f460f5402286e9090213a426c806703820cf40ad8201003a04e402087190c720cd40888fe30c06065e48887dc808b0aac0668fa307aa065c91a8b490a3a1bb409c80410e3201a407786391c0e01120cbcfa3067a033424e85bb0b6a064468f40cd80820aac4828fa3067a033436e83db005e065c24c944a832f16ec2da819d1a3d033615589051f46019c066819705e616e42dd82d3027704ec81342f38932050c03c42d383823e8c19e85ad18922da20cbc0670556010448281c1019a3e8c19e93490bda065c169829b05421b8403c84991a1e4dbc2a38ec920661dc4358875685a70f6c3748bc1090216d20e0c47916a5065e813858302771f247ae8f0c819b0aac020890500ce04e409d819d033e03d40cb83db11ea033415086e1093a0aac02089051f4604e46878547098e00543a084ba82770aac02089050276120437092350b7504ee02089051f4604e437483c9060604ec0be86b50e8e131c5fb85ad10e904ee09c82ab0082241418185ed019a019c37484791f46)) (q (ReplayFast.packedGroup 6 0x2c1d1800f0036029c22f8c5e814f003c00583a715190246009800b001e0e8c02c802500064db440481bf18be0c2457784210aba5532036c00b001e0e8c0368d0d1012317c7f1406d8c7a0444005800f07460094034873d0bce318c0568c571201006e012800300da0444210801a80db16fc009800b00b201bc00e8803006e01a439e8d8920ca2a5201bc00b006e174a011cd0d00d1006e65e805880330e443ba40139ac2002a007c00b1ac2003c011800b00b2009400c80690122273c00d88030222029c993845f0d8e2a2c0098add003a4bec38d845b00da03064d189a10dde373c8448266814f003c011801900d2024400d88030222016431b8ad9129e2b74053801d030e2b7a00dc0690122003c00583a300b237dc901873d15b2004c56e90650039006600583a3126e103c023899e801f002c1d1800f012201a42278809126e103c82982d10d1a267a007c00b1ac2002c3cd800f03c2549400d85f0801f18dc570800b004a003c0348d0d037e0c2422d89a51d1e04743b6400f8fb2009400790231272305c22d400f80b218dc5708a73139e002c01280030026003c4d189a1134a269c5ce8c711d1e39044d980190e7a2b642f8868125620754545804b227e453442140198f760064005400f8f76002c00780198c962b7a007c0250bd6000a005c00f0016040c9cb80fa801f040c088800f004a000c0348091154244744d085eb004a000c034800f01222a8488e893b11860cc400c86370206044400580c1230629cc341838d20b2049444e40c1801e01a404880c10207003c005802500063224081806901222a84545838b225e1b1c0b782488207002c644800f010e092200cc00b001e350476283af0be20064007844f00d20244005880d15420444901802502ca000a05fc9e508d1021e75d82e2801f002c01280030d8e003c40180871b32094a043c00f10060444404806900161b1c7648086814f0a944fb40878e7a002c01280031f66268c4d08dd318a244745518a6d17ae3f52007c00b0d8e3b248219203071200947468c7f1f42089c0078087000602fc46180a7223a18f47f180ed85c601a205fc05900161b1c764904324060e240128c7f1f42089c007801d2082127405f86ed00061e6c0508e4f03c2106c14c826d00d24f0c6c5910d0be5029e01280031186374c88e89a300d2113c9b6829900223734088408795463fdc5aa8a6d1a6e3672007c00b0d8e31fc8218fa12082127405f822724060e24012800300de3434088810300d20284a7988c28017002c007965500de03ea007c00b004a021c053800f015a311c3058670814f002c0378d0d00d2044402c873d014e2a8c553894f1555029e0378d0d00d204440128003223a2684344408780163434034806f0222009400180872cc2558a007c00b00de04440098025001d021e005806f022234340348013004a18f439e80ad001f3b246cc815680171e6c00e800f010e2a84053800b0c86006c0f0400b801e021c55080a701da002c00dc01b15bd002e00780871542002c03440ed814e2b7402c844f15c22b7c00d907302210306012950e80170094001911d1276044481196550015029e012800315ba01645b88ad91fe6351c491911d15be01a44048b3e810f1e6c05381e105321e6c05381e1010e065c043801d00d21cf43cd80a703c24dbc02c8025000615cc076892318a231c488e893d0c1e492c59c85f32caa2a12053c087003a016401280030842029c034911f15462a9c5aa8cbc814f00940018421010e007402c844f26da427c75a801114b624d45764087810e04442f3801d004a000c053909f00d2447c8e68f2c814f00940438111003a190c2f380030182354c08291cd014e01a488f8f2c814f00940018421089e4db461880110712319a043c5bf003603bc581400f812201a42278593003a0164043800f160a087448a8c81240a09cc577400f80b215740488069010e20242c9801d109e38e4554800f189e067447085210836029c95b83af0ada00947468aa900b201540018aed03822f6c2cd859716da035424781fd127219ec0e8814f020a39f485b41fd969632045498fe1174e08a20e0c059004a000c48a891f1696320454988bf07023f841478ba70bf6043c11440a794f62ddc576400f812201a42c98087109e202471c801d0ada113c0128e8d1552004402c82550aba474400784ed14f630b40708d4b040630ac48d83e11d1e1e645da87cf2d06066c37680a7176e1d9c3d7830908ce4a642198d310cd2177a043c09100d22024012890d000501660128003010e2b1c048806900b2070482982528383021c563809100d224dc82d8087158e0244034840f0746113c56880590222343400e8d7f25e21c6c3ee89a3134226944d3891912263a3c720859714a617f45e982ad09fe20a4b384059838207f45388087158e024403488091a1a2b242f8805916ee2f5454f41fd810e2b1c0488069101200948e881fd086a2fc414f82e3196a2b3a14fc087158e024403491d1089e213c37c8ace83fb021c563809100d24744404844f13521fcc8f281dd20a607f20cec63d0b861612043c087159206740e0c01b159d06760438ac90afe179c4e58111033a38741d1840915a2318c03481c1159a1c6c8e68a8903961f744d189a1134a373c747908904b6080400e8267922631c40128003231a) (q (ReplayFast.packedGroup 6 0x270c509882f144621947f08227047208b45538a850e824f9227ccaab015a378c54f44f580822aa2279c7ff1302309c0a18299154215b42cb848d15522fb437f90f1186e0ffc5d292e489e30cb474683ff0ed113be3d080ac89db15b479787c0862b18fc0c240c9861e0322097c12f062910f625e843c89d719242a843f7895a0fda1dcc0730771006e9b2801a839b307c0e644e7ab9a1f8a1a1c7ff068513960398c2889bf17e431c44d38bf218d200fc5f9003d05fe2fc817e89a317e431944cd8bf239ea263c5f909f1130e2fc84f4803b188400e44bb8c3a00720bcc179003912d65e3801c8957182c00e44998c4a0072240c629003911ee316801c88f3184400e416b82d600720b8c171003905de0bb801c88e7189c00e445f89ce007222dc62b0039113e331801c887713c400e44378cbe007221ac4f30039108e275801c881730fc00e44098b0e0072203c58100390f4e01084bd258d00e6014803882eb05d40884397884e0e5a027c393009d0f463cb87b4879f0274ab943cb8ada11ca1d8c7c707610f261da86888777152c08843b9834226b21dbc70702210eceb1180fa8033289400c43af8da62f620e6c41503990eb603b8b58875300a444043a78b12102a01acc2100fd00ae0158034874700b451b438b8afe1702002c02b00090d9e19e86ca8687103c3e24335805e2152182c7ff0a110c0e39b90aa86030b048da42fd8e0622820edc04103b50bde9bb80fa85e727f408142ef9e8a0302169c77d03f50b46a4f81e0859b23340ab42af88fe505a155cfe502c90a9630d801c835306a4487429f8c460072147c14122da040a13ec3210f0d00669a680188007000c3bd42738006163a136c00304f9099e00189788493000c67442298006222210ec0030b7908060018cc4835b000c0d641fd8006169a0f9c0031b8906ce00181b283b7000c28541cb8006262a0e4c0032c4107060019636837f000cad0419d800654820cbc003297d061e001904882df000c2f7416580062a5a0abc00313cd052600183b28283000c58a411d8006203a088c0031635040e0018ad28203000c2fa40fb80062bc2076c0030bed03060018ae2815b000c55640a7800629fa048c0030db101fe0018b0680df072435c406d903a218a034c003205e039c2fb4041a6c601043988d48808300ec39886f70dc60104037854119e249fcb094059a69a1792020c6f72a6100de9718ade804b03849ce4023868a157a00dc6e500fe1b8a00cc0e701a5004e9df93f480231cac4128964801f000c5a7400b961e000e3cd80190016000c0f088030dad000e00780130046009400184210fc2269c72089a318a2006c00e80591cc22fe40a0400f8026008c012800308421f844d38e410036007401b80591b262bba005c0130022006c00e800b001e00641d183a701f61b1c03485d325764b1c08880f127f20104826401b8026002c007806f0222009400c90f900a600dc1d1800300da0504577809100364cdc08681db07222a543678d22812301b40098b0c80db01642ae802500de044401190050005010600c800f0dda12745e4401b801e16040058025003243e43cc8eb30202486200cc01b0032007200dc01b006e2bac2b9800b001e01640098b050aba008c2c983a9074e29e4548804b249624f449d8b9d122641b489f8b950bf9006600d803715d6002c0078025000601bc591811114f20e9c00c8a90806f006c0098037160a002c00785e72a4a04440118059004a2fe4b208938806f002c635800e8047003c00583a3004a18f401185e70afe318c9c695250222190c00e92450159008e31e801b0e7a2164076873d00463f8a00dc00b001e00940018091014e010482381cb00261a7401280411986004c02c801b049a1a74048800f020600440a480410e4a1c9c38c800b00da03044f180250006029c82383a30bce18c407c80372102341433e8bad03a2210c41682af00f2127c955869907a20d9c16389f505fa3d62081c01300b2006c34e80fb00d2003c005806d0402007406089e3008200dc025802500061f7482689a31342269c5ce8dcf18e2233c4898e41259642248408d05175a040c11784230d52295c3c882b68207212c2bc825c81830164839804080db004c02c8041014e01b2020c0a700361a74007879b00820782053c05900361a740488037014e07cc00e85730b21029e2df80130d3a03ec034873d004a030402c80fb00d216fc05340fb801e002c40480ef881e10543e840918016003c49b80690746318c39e85d30d3a04440098025012203064d1868881230164048800b001e24dc03483a318c6029e39e803718a256c2048c00b001e24dc03483a318c61cf42e9811100b2004c036d07315dd00de009800b001e0e8c02c8141006e044403680a7129e444c3db406d806e0444077869d1a1a0244036801c814f004c02c801b0d3a00dc08881410016003c07789bb0e3600940018069129e29d482380a7039600743ee80c1209903be00783a90015029e0078201001501b601b81110026050449a8058806f016400981410016003c1d1806f003a200ca92803718be444c034873d20c9006e007800b0746006c053806d00de0074401857318be2a32036c059014e004c54a869d022201b483940a780160e9c007401b8d3a003c00d80ef0d3a004c02c811100da029c8398a94814f) (ReplayFast.packedGroup 6 0x270c3ce898712fe2e4460b8f63214a3e1c3ee87df153a106c1b9842912921aa435687eb10961a1425188190166126c274848b144a0d4c20542db84da0e3c1168ab1073243cc07383e1005e0c8c10f82db04e60a6c9268a9c87330e3c553826d071e08b455880e707c20e242de875b005e048c2358aaf0f3a26044bf898918e2305c7208e111bfe3e1c412895d10861ef416180630de64654487934485931b8c37e842300f1039e073826d071e08b455882c90da61b2487942c98732039c1c789c304da08b4558802f0b7a0e242c689b1155243cc39182c90aee2abc34982f3093e01e43ce818103be25fc4c485f5182e390437786f11bfe24822c6c02f04da039c38c838f06521e14405859481cf039c3ce43998f3a0e3c017839901ce1c6455486e329861a4a073c58d071e3c24557897f182e08b45588b43153a0ffc01785bd1d0e17bc2e1847b01ce09ca2e1c079071e09b41168ab116862a741ff83891bd236022c6c58d131239042e145ef88b64d422e1c1d113622cec17943998b1a0e642df85a9936209b41c7822d156225fc60b9313130e2e44747824d24a637fc425808b17be22cc2d48aa721e61f7c8188373088116a6364826c873325fc60b858d071e2a8c1168ab11fee0e643ee458d84da0e3c01783890b1a11ac2cacf09155d11ae194822d1562202c23581d11f2614f42ed8a9c8b1b0e3c1168ab11e122abc61b83ff153a10843ce926d130218f47fb8643119e102422d858d1e4510663ee889b0cf10e36213842912410d3e020800a85b300542d494d6858b0444081814104ce485a035c08700fe01ac00541938ada350c3ce40e782e23f140d1840b01ce10d400e409d85761efa017c02f071e08b404e86f713621bfc20091ff03be1bb41c485f505e50276a4e802f8bde02b41c680a7005e077c2f9402f8b860b1408e8111015a02743768389005e2684638911d0f7e07ec1f08594805f170c162811d0222050416880ad065e027413683891bfe00bc18e801503260cd423282d908420d3c0fd42d98fc2002c31e82670c8647fc204816b82d612ea0c9c6ed0836297c3f087df195207ec00586430e46210443283e726fe4f745a891ff10ee228c4ca9119030222e4851835a805f11ac234802f05b2106c52f87e1083218f413386430326102425d434f87fa17ca162c5f9013a07041368389058a0ca4385880512f50b1608886ed02821ef44cc8e41058a18f41a6cbf902050b16376809d038204443de89971d1e0b1418487f90e320a3a162c6ed028209b404e80ad071a029c0e082c5069a0d3c00a92b304e50d3e0ee8eab022e0b64b0881ce869b1c04139430b8e9a5732162c11102861ef44cc8e4101f6492c081409d8dda17bc2fb822d071e17e4116838f02220e34053814102ae050c290809d0f7a26647208103249603ec334828d018215fc2f48b9b00ae177c51c854709724d3400586eb03fe259a146c55d0f7a266472089951232265c2b68bf92cf249642cb8b6d263e1a0c322834f069a123c48781d9117621e41858869051a0b122fccc3d082609222fbc5f7020617dc056838d0bde050416886ed04e647fc37f81110bf218f41338643081210ec14f8195054917e62ae81810a42381c39187bd131e266460b8e411bfe05322fbc5ef0dda0e24200838f136217cc0ef82f30b8617d62ae8aaf023a1e745c58981061231c476c846a8be747fc13945f18f86102a2f7c6f704e517b686882a5084630da2f5c2150d31179e8d5835a8baf193c32687db0ed60af48ce86bf025d174e02082728ba325fc60b8643114d173621182a48ae318f47db456f852609ca298c71b0f3a30449108e01130e15bc2b585710a62193c5c884b28b9710ec37145c38dfe09ca1ccc9b105de1e744c48e411cb225fc640856b0e36431c3918ba7073117060b8801c8733437c2b5884b17be40f467d42ab86920e6415545bd880202b41c680a68b5b080c1f088308b4f297c1ec45a5804212f4512848a8b33014c14340c3803e030a2caca5f08c91646025839104c1163e2428c088b1b056c25d458ba5a61b022c4c6d306521c5c34943df8bfa45a433e42ff868a00545cf82ff07bd161e1a28a08863f055c07d826716cd0abe364873b04820c7c3608787055e1a4a10cc0af0f9e116c9c341f7a0d61b1410c81f7173e01e40b483da84fb4b1c13e809902e606ec1ed427d94d209f49df4585868a1b141d78f011411112e52a86c50b024e2c8358585085e10b453492d319c24ecc788844b0f0516163628581068a41ac7c88581068a1c341ec816d1de9160e118881e8b03127434945778d922efa2a5c47b0a9515d607e854487bf05e41ef455f88121e622a8c6430f59152e22d80788a8b4424a0781ba8a8702640dd8d708a7f113c21b80148a7b1f3c3e6845b186d07e62f485e5010212f40fc451d854a555400e450b97c63b8479284ba8a130bec92f44f985f6091437286eb00421c142a084c2896712cc47788f3102a08d441244f38ada2d5a116c0ad0f3a13d455584f3155e260463881430f7a1bbc3e082c3131239044e184f90c8a08b428488bb1825142655584f3155e260463887c113123904284422d955613cc557898118e202b43e089891c820e5411685098316304a116c14309f219144c48e41155613cc5e98aaf130231c43de86ef0f820b0c554897f1696)))) (q (q (ReplayFast.packedGroup 6 0x39041a642df8012022414680c10282040c2ae815d05a216f4239800b049e03ec912893d1272314460b80a4851b0574168808902820a34004810305d20b7c136808902060ba423d845b00f200bc2bb42eb8536545452f847928950ba6321856d17f224f449d89391232244c60b85970bfa1f7416d8493091e14bc7f542df851a0024017826d04e6164c9a887d5186e104421193f325110a360ae82d100120224081814100fe15bc14682ee856310ec52f428d8aba1c6c3dd8089015a055c2de812304da09340b98229127a268c5fc85d70fbd08a638d855d02e60af41148919173a373c0b08b6d1ec6038c37a918109222cac26b41738aba1c6c4b589711232373c0b08e4116da038c5fc86830c9e05ca114c55d0e3635d4415896b12e2193c48c8dcf02c239045b680e30d0605ce0f1887d03b105866e789190e362db42cd878f20e6193c0b0415d801200bc4e68089001200bc3ff8255049230dc5d28519179e09ca075c11102060504162910d0e3206cc3fc4009801203ac044802f0b7a09b40ae827303ce02cc03f84310286040c0a08e9301f619a43bc87f927721ad42b281dd022e1f9c0b4807904520a2c27485eb02e50a2e0a186e90a3e0f544b384d08453143424d92c102e5079e15087490dc906ce33487552481057600480eb08620224017826d06161b24005874102fa3d9c334806e81d702240a08111001203ac0d8815d0de209b4364830b015a07ec88e893b0286040c0ab85bd02460b140d982ef17a60a320d8c19d022105760ae826d0d920c2c04480ad03f6447449d8143020616f4091826d249603ec0d982ef0ada06c20d9c38b180506c62ae898f17fe265445c8919015a07ec88e893b07ce055c87e931f03621a0c0d988ba82bb09b4364802f20f903ae0448111015a07ec88e894d0012050c081814102ae00bc03f80eb00161bbc378815d04521c64372828b03ce55b2114c1fb223a25341f3832f1ec6079cab6946107820ba41b9841f1146449c43241e783f60f9c46941e39ec60584342881882c33d8c35486a70472290a0aec15f02ba0584417883b14963d8c40c8685094e1a9a075c0890282040c03f8111015a07ec88e896907ce00240a1832f02ae16f4091937f0aa626540758b5127ba078c17582df1e65078e0b0815f11720f9c432884b10ae0fcc34381e709da179a075c089015a07ec088937f131e2ffc4ca8141223a25a4081807f0aa625341f3800902860cbc0ab802f0b7a09b41268373083a107c0058843109622b4158956d02c20c4438c86e314720fcc0f1868709da211411480c1040615cc72d80eb01f50fce2bc91b310310c467b18a430d590ac614586e50e323ccc158831086b74c4c3ee89ff0fbd0d4e05d860481670c8c1fd829b09b5002616880890222040c0a080ad005e16f413683890aba02cc00483530c9e19341ad88652626390c4d3435b805e0224056811105a209b42de80b3071200241a9835b0282040c2ae8157049a3b3c37786f1105e0fbc7a49347132e263c1ccce8f182e175a1c7d207070e1d0c52f801503ba045c0bb81ce870f481c9b286e3087610d42118a5f002a4e2c011435b8c861c645bf87db0dc61b9421d843508460a2c5a081fb0036297c1a291da86a70504081855d0222055c0e943418e460d0216dd3131bfe0d043ee41d383a619fc9d6893b12721c8c3908c71182e30943de8dff1499074e23a8f4880130474088832f024609340e882db00c20fbc7a481d3030606244ca8997131e22e46e98e8f182e2ffc471835b1e4607ec00481cb0fc21c645bf841b08ca1b8c9c584d90c06108a004c1410206157460b93130c9a212c4478861041a00240f281130bae0e1a16dc1110282055c09182db0c9e19344878723084e509c37786f111750b6e0a0812301ce269c720834d0281039e9898dff0fba1c8448740b38282040c0ab8123049a1924073855d01661a0449d893918e2305c96d8cb1184a4c4c0458865116620bc09786ef1309039e5fc8de71e9102ce3249063182e4b6c6589313121d02261c782db153a039c52f822d1562022455780b3005e16f4091879d0ba22aa4179c7430b95039e1c7826d045a022405980e707c200bc2de838905e6118c2308eab023a074453486cd0f0e153442d42f385e60e3c136822d0112039c1f08389065226c408e879d0aba11946af898885b70b6c4d8838f01122abc1168ab10842270c3ce926d130225fc6388c1705ef4c4c0d342db816609b4194802f0d9a0b6c697890304e50b6e39c87870a721ae2044c0e7071e08b455885bd0f3a25fc60b82db136202241a98cff1552093c17b435395621eec1cc88d9262637fc929884081130e3c16d89b1045a2ac43ce89891c820bcc72c8aa901120ed42d4966a811309b41c7822d15620b6c4d8824d0b7a048c07380b30d3a1eec3ce89871d1e345c4bf8c1705de15744c48e411cb20224390872306a6210446c839987e601841fa4353871e08b47048ab081132d0c15e876b07e6235446d88d911da20e4458804d0622135c26a8089096d0b6e136838f005e039c1f0838908d502ce1c7822d15620e6487980e707c216f41c482db016601e40ef83530f3a25fc60b87df08360474232435384e60b6c0598079071e08b4558839921e6039c1f090d11d0e11ea059c273071e08b45588399136243cc55380e707c2) (ReplayFast.packedGroup 6 0x1e423d86431bc6055456346bdab6a2b6235dc63d0c8610242ee46b981fe2d0a285c63508e617a428546b792fe305c3218c551f661a0495f423d847a2bba353c61b0f411a862ae85d68cff19fc54242eb96924d44179845b05d601e223cc4090a7e11e2340c97f182e260432180b79bfe02da19dc56d067517ee1ff833d0bf616f423d845b00f20a6c4c89109088e47f233fd0f319222a9a17acb8705ea4254022467b88e616f22ffc607001229ec554832f0bfe2e5c6ed8d05057e046223cc479097605dc00a40b7816e1f7465183408aeb103c19e8cf50aea219a339d42529590f265a183c90fb651ca21ec409086a10f42454671881217742ef8a390cdf26d414f466dad06032ca7a85e0859716fc4bf8c1721062d0c210863d0595198e20482a5097628e4a99465f8cc616f61ff865f2bbe16f4205466388f6116c5a48079051b0a6c146465f87fe1f54aef85c1086a10ec36f834514be498a32ec4092a761e6425e81148c9700243d046359f6e18d4a1246398c863eda31ac42103f118ce3049083157d005e1d080168c63103c9be462d85da0a22315c2f52b8d18a6a82919284d715b413546278d0e189640a861e8c470cbc18a933e8c43191432e867c8c3f217c43281130ea1173e7b688ff125105ee5e985970c7e48049258c7b013e05ea242c8950d721aec3cc84bf05f6438a1e6c641079910163a0817d098a1b9417d925f090a530c2e791a684331c3c202833d043233547cb81950a89187626c93588c37190c2b6898112fe26247028c271226305c5058e41013e165c2fe82f1238211c45f746178fea0abc4fa45358e5e42aa008c53500211856327917f1b5102de2b68c27016d184629f81170bc902de489859b016e46da165c98112fe305c5a5905901fe041409181f283431bfc3e68bed03421b9437182cb174a01e2307c6ff0dca1b8c4c694c321e118368f8860b81ce19f2303c2cd1385180664689d28bf7475c23d845b23e62d722fbc927135e59e210cc4050f9d02be057821908f630f22fac56d2cf117ce6529243144d17ae92187288bcf283455d45d38f2e2d1a2e7d21904e244d22e5d2071e624fd4512843d1209170e25a84ba8b7b05c47e245b38546008a037d3f32269004e0f3874100de2e149b280128b531b2473a838b08a1121e19883e5090d142666d8aba80df1d04372817d00de469c36485088b3f1bfc9b28fb501e23c341ae4595812245621aec6ff0faa0f849c3849f0b7603541ae40d781ae041c098408d866602322c6c7dd0e32023a2b7d3730bb91586211801d011302240bb91408aa70404040851d0b6915060b8851d0b7616d407a8100863316d418c849f0d164e2229cc90f11763cd415e45118c5e101c28585110b6d142e203850b0b6d147600e8be30975142e203851d0a1616d2263c5a5098e026c2a0897c8a5f18fc3218af48a3f398457a41cd94a20732288c4230a3901be0be874100dd14364da8f6b1a61136e2ef8d4f0bb912b608085b68923002c63c8491298e12dc23984ac896f190c02e449198f2124437684a6895b002c3cf897f182e07e437693512a09129e73a8577093e3c34a29449180162c341a486ed294e4d44239864314090d7634c820306b90f36322886484df01dc03a95df16920ffc0ae41f998aa101c239826f186e0ffc20987e10fbe333c31e82a5097614342118e2f0b6a16eca6381f915d909be3f08c5508e61f54203863d054a12ec288826f0b1e30f40c885bb23263b84ab8868b09ce303a137c47321a10716239840708361f6413787e10c7a0a9425d81c5286e16ec2868c3721a253b4770426f88e6101c9a88a5f085a02bc2238491020216dc1e6826f010212ec2a0801c892311cc203853f097605c461e447988760a9223ac0a70b7a3254056446b9f1e17721fac19302210dde90c910701250b4621186e8812f088472f809684e724b41b580f11b2a48620e3c3690f2e1a64a61851c82cf007415281c71d79033e00d8b44814b0fe4179920714be00540bb8ca6811305c41fd8fc302f100be38c814116fe1c6c1c3807e80130ddc04483f504ce02940a182d101f60024081802f0e3209cc397807f0fba12b406789a2805f00bc13940cf98a2373c0b385ce805f02940a1808900120b4401785bd019e09b21bbc00904da0ddc369846a86ef02940a1808902061e3c1fa826705a203ec00487190fba268c6288d4706ed11ae004802f04da0ca43c38f850dc609ca1bbc07f0e5e09ca0b3c3770d5d02960448009014a044403e8272814b0fd4004875b011216f4091834f05a203ec329857302ae059c62880a5134231c4489825c82cf268c07d86531bfe059a1fac0090ba602241c4826d0b7a00bc004827305a20ca405683f5019f1b4c06743fb886a1b8a067c329019e1e1a1fac07d02221c648a0873305ca077408b81fb14be11841f083f5039e05dc32181ca87eb18f40e540cf80fa044419480ad1f0a0fd403a8561019e07ec17287191f81033e1948a5f1f8245043bb80ce87eb3e1449287770dc50f5648a8c271232320449d86a086e7108c59342df923222ac757859e851b43b4175415d85e6108c944801d054a071c16c40098012022401785bd051a030416f815d080e1f5461b800b049e108c371801d0b660a920aec15d05a20224004802f05be4d440fd81410623190c7d982ef934e)) (q (ReplayFast.packedGroup 6 0x243d08981184e181c12680ff010201a49a886ed187a06040ef817115522b3c81d81a3065e159c5c580d522661c8c15d8a330926168207fc009010201a4091865f04222afc31984210b7e1e84841898112fe193c60b8b4b01fe4262108c081001202c4034821104a61e7c4c48e410cbe183c559966b1cb2024455b87450d62359c204861084230eac32f86ff0a7a59ac3d086c9130e25fc68b8c1709ee15740e680cd21a2152c10f8323042255a497641cd809209e414b84d68163020404780690162002461a850a816311cc2039351063230f42f48540811f11cc0aa90d1186e127c21184ae8103023c0408ae10c36192a047c0b10102023c30787191d0d023e04780b180120732047c64300121bfc04087a112fe305c3ee87190dc6530c878955d1cea080c2a390f28103023c55580b105560202058c069011e07e4321815500121e84841897f157e305c3ee80b10e321b241c2838b0ba907e62f4823c811f002404781cd8c86158a047c1cd0dfe3f9c4bf8c172682315438c87db0dca2634878849f186e023c1298de3156507ce61a8638839b002432181550ac5033661b841108ae0b442118a3d25ca09fa034c069161a03340348a7d072a1e844bf8c8112a62d2c4c08817184e2b840e28aab018e2a5430d85fb022a2afc1028b04838b03840f99024819b01a453e839501032c340aa84171556524c33d859f0e3212da034c0691fa602043d0897f182e32040e281cd019a07e47db864915da045431441f9881e0a0c2ba833d088e0f6407e817129ca30f42a59350822b10242af9245022903362078639019a0a0c2ba833d088e0f6407e892d226907360e2840f010201a47e987a112fe320460b86ff21a207342fd854b0e9e088c201956924323b7c1fd871901da02441d38b430ce507360e286ff010201a47e987a112fe305c3218c550fba106c38c80cf0d6d071604080691fa61e844c48e4112fe2d2c60b8981102e071410a942f010201a47e987a11302205c4bf8c171696262472081c5042a18f40e68491039a10240e2808100d2094c7e987a1131232bca59897f182e260440b8c270abe0cb40fc8fb71552543c5378a8724a6193c6ed931310ca082c10385f683f30d1425e811581da04520e6c1c501020b2a0e2c08100d2094c7e987a112fe32044c088170dfe07140fc854b08b60a3433980690102094c37f81c51fa61e844c0881703f2152c22d828d150e29bc54e89871722309c0e6950f0bce1c6c11886a90f1e352a0fcd0d10b7a0f841e141cd84a6157c19681cd2a1e2a745378ddb01c207ce101866721e107362de847b05d5071604080691fa61e844bf8c170c861f7438c860e8103105c04081cd00d23f4c3d0810112fe3204066840708e6154c2db4081839a01a47e98081298e104a040c57f039a01a40a48fd30f42261c4bf8e8f182e07cc23981c503f23edc31e84bb054a02044da821d0bca12fc77041f98abe0ffc033834526a20bd43769559279907ce0348fd30f4225fc60b857f039a05240fc8643096e106c7db871907fe019c3cc82f5279a0d120e6c069039a0a4c7f3897f182e04040f9867b08e6144464b41f38dfe4d0438c86e50dc60bec8d386c2839b0a4c0348fd30afe1bfc2c987a104a6181c4c3897f1312345c60b8e4103f2106c0e6847321a209bc61b41cd9fa612dc32187190b9629bc5438ab305b6012c2ae908111ce3d3a034c069081e10fc318822128023d2c90c80c7298e07343ce92c312fe01d40cf8c172a6e13dc3768566839b073472d40c78c62486420794010442055493492c280d301a406381f3285e0f6a0f9c0c700d2002408087a1130e25fc7478c170c6a0e14a6381f2870b1b24253838b0e2a30f43899309070a150496c8d8318a9031e034800902aa1e844c0897f1226305c64080c708a2197c1e4867288a3190c1358e010d65031e0aa86c9018e197cb3540c78dfe190c9a0826b0e32031a0aac6ff094e0a4a034c15508a20f6c31e806900121e844bf8c170162124227bcacd214a2aca1e3c447078d1246076867087b700243d089891c8225fc5a58c171302205c1ed445182aa01a4a63800908271e844c38e8f03e72aa4248944c80d3055400480690f4226044bf8989102e305c5a58e4103e6190c1edcfb70bfe03420f9c06900121e844bf8c170d9205541ed821f0a962aa43d0897f182e0f6c101855f065a10244c0881706aa0d641f080d50faa30f4389850d03e618f42278ee51f6e163c2e043db88121a5434b8715187a152c28e89b502e215c40f942cb80121e844c48e4112fe2d2c60b8981102e190c10ac5ff15bd01a63648155001215fc3d0897f182e07e420d82cb042a087c4998451043e3c3410a857f0abe129c61e8691082616d42dd808100d20f6cb4144519d0e190c38c8fb711ae0d1493142cb8d2a1a5c38a87132612127427b84511f6e18f432182a482ab055414980090f4218341658203043e151a306c97f182e2a848798b430d01151e004832f0f422624720897f182e260440b8c2706aa0d641f0818d21a2152c74386430c1a41ba165c2930dfe43c407694c3164e1b8c38c85490a8e12dc2f184090cdd055637f86c91cea15dc253966f1e02080c89a8a25065a055400487a112fe2d2c5368aa10d022c8416546818d02197c54e415580121e844c0881716fa0d641f090d10a32) (q (ReplayFast.packedGroup 6 0x40c003814102ae1eec11440cd81820714053408782aa001c0f081410dfe1b242bb929d1e022894023854b0a7e17b2023c0c1002f0ba40814007819a011c0148343081e4d4c3ff814301de134c039819b2342005c1c48087000e29ec3d0897f19023792003c029000e011a043c029019a011c3ff93530686050c07784d30336005c0cf840f00e646846068799010e486423f80ed09b617843358d30810f011c04380cd00521e641af80910d2d03be02380290ffe03ba066c04700520d0c9a98143073e0334269804700524d4c207859c819b2f449a98305076100a602387ff019a03fc014811313c62a545828aef009e2c3438c81a08227011c11680ff055600a43d089891c8225fc6408b4b1302309c14c82550286054c08a8adf0bea2db48f881590225045602380ff019a1ffc051c09109c500a602387ff01462c3402387ff014608b407f82ab04aa0a640a1815315be4e742b6802901c6038406d87a1130225fc4c48c271696320472081150c7a044a08ac14317a6028c2df87f308360452089cbd30ada165c6f1809f022503fe0238299045a03fc09d8aef15c218245bb8a7d161a0a643ff84e303421ad44f48275088904ee023825502a60a643ec80ff17c2002411681430f4226044bf8989184e205c5a58c811c8204ec09e81598c7e2bb20a9c7ff1d1a10c4278413d8cf2156c6f18bd315be47c42fa859716da044e33e8621121e07648e4887910f621744738a21022504ee0048299045a1ffc5f6844913d20f847468f4c81ff011c3ff80a3161a011c3ff80a30b7e00240668299045a050c3d0898112fe262407f8817169639043f987ef0ef2106c6c78e8d103614849548115984e24a456f91f10b2e2db4156862106fe07bc31240ff808e1ffc12a8669086613c418e82dd0c7a028c14c822d02864aa44c48e4112fe2d2c4c0891300122f4c33e81d108d2119c1d583e107fe06fc31090f715be351448740cd808e033458680090f42011c0a18299010e1f645f080cd131239044bf8c811302309c34e8adf02f62bb2066c7ff0e820682058c2e3252a1ffc0a18741274613e4a57801481473704b2d866924f101260518a70808f012406680b10276011c589865f01221d3a023c13b009203fc58c80cd0f3a260457380b1081e045456b8055008e2f840b7813d187a1f542a5822304ad04f61d081df01e60562023cb2f008d045609d8049019a2a6c1c980ff16321e744bf8c811302309c57380b113de2a0c08a8af517c219946d28f750c8e2b5c064c79d130e345c642855d009653c4064848d17164cac131413b8092033407f8b1915ce02c42b68cfb091a04ec4ec80910d2504ee2078ae71536064c06a879d131239045e9856d072625fc6408b4b130e345c7478981184e27bc34e817b15ea30345c18ad7158a15741a38bf9066e1a0c31e8645031204ec091853882772b5c54180ed009645e2066c04901fe2b9c058840f28020e7c06a879d0326261c4c48d171c82033458940ff8162103c0248415179502c60248b130012012437f813b294a1e7c32f93511302309c0588ae70ada165c24690f1095e263428790ed09a6297c91a40b180922c64004813b0f3e262472094a50cbe02c407f413b81fe048c37f8049156200240aa83ab15ce1e844c389891a2e390409d80cd8dfe14f432f804902aa2c6456b966b0aba1b240e680cd21a2152c23d8bf92aba18f4a618d191662120c14f899d1aad04ee3d089891c8225fc5a5898717222604613832f163227bc2fa856d273a165c06d8bd30c42123473a8b0b15ae15742478e930d06189411a890e81ff1bfc004804915622a0c72a898112fe309c40b8c81038a2b9c04781551cc252940a4821707fe0d74786862f053613948768a5f098604ec72d8f43059e1182061c105239102c6127852f17f22b5a034c44f1dc901260348049016203fc3ce898712fe3a3c60b8b0d0186054c7db863d081e192457680470122531c27b8d750dda1f540c18694808f10241d0840f0f3249142e988950bca011c09e87d506e2060e111854a82a70e8493887130bdd030e1d0840f0c7214ac19e91d524e21514433854300ea030a07fc0b100d20124207822128020e9487f80d50f3a30f456f89810d32309c33340b180d201241d0840f02461bfc868841701021e744c0897f1312309c60b8e410162197c2a5874f05f2088c048848d2986346423f8b3106e21ba424187191ace035484c81dd0b420cfc5f586bc81631e744c48e4112fe305c4c089130c8638147cc82f10cfa46dc0c1861b17a6243a040c417081e434437f937d087e08847a58797243243fc87894c309362cc459384d3133a152475e829e809303fc586800901621e844c48e41130e3a3c4c08817009203fc03481231eae193c326808080df262472089871d1e260440b806e810300245548a9315be40ec037c32f229a1a0c48780e303160d5a024c24d01fe0024058808100d21e844c3897f1d1e305c0248fb70c7a02bc037854b0e2a15da057cfb709ee1a848c9406f87561b249f985f109760a947bb94c31422077c25a968300de05bca06815280930024058860700d20eac07f8081015e0344108854b0f8e15dc10f8323075a579413f80491552434ca6387a112fe2d2c4c38b911a2e3a3c567903b16060cbc6f1876b09aa3d8c3278f7f1485084605880d107fe) (ReplayFast.packedGroup 6 0x14142839081020a53c4267863d1506128c2f485e282f70064129817b05320c64014417b8f422604413817b06321d6c4c0898712fe205c6428c17160638446ff8f8712ce0d144008e5b07da080c189922915250c661088c35054f190c37b8c550fba08962e2841b0e321bf400d82251cb63f2c1a283fd07b105ee3ad89c715762a1c3cf8981130e25fc4c48c71190a305c7208f491c222acc1188dff1f0e2314432882f0626155c2c883f0818b1b4c37b835d0b020d1200cc6d30652006455880c5154632dc38c80711551031600c8aa704fe2ac419486d30f3a060c4c0897f18e2233c60b8b4b1c223e1c6ff808b108222a443b80c504222aa2062caa704fe2a7474684210142416415b80c480a708dc148401986521b4c029825504c6006415887a1130e25fc68b8c170fba00a438c86f7228e1e1c246854d049e0c64267401980a6095419486d302f60a6c00c802882f71e744bf8c170fbe00a40a5c71900e31bdc038405386521b4c0a587a100a6127c24e834506ba2c4c153817b19c6101c1ad435d8da61bdc3cc8f0101e10d6e0b8835a854f0d149c583290da63c04492818302f20f74a0783d92bca0f1c153435b89021472029c6d300a50a1e240849900f1014e3d0898118e23b8a00cc3290da61bdc8a3835b1e02160424f824b068a4e2c1d7816d00320f640298447050d052e3699121138e2aec5628ab3157a451c1ae848d156e50940a5435d8da61bdc8a3835b0d2a3c042c0849f04060ebc890902f06522b143ce926103060f8424084b50346092c625845d0b31021e043898086b71bdc2c442658dfa0992120c2410e8a10b41508f50851745bc0884045808a1b0c47c93cd277e297c0114007800e0a2a162c00705890d5e00383f481d7001c07541b1800e06c21aac00709bd0d0e00384d0867f001c3c04003800e000a18ec0070ce90c6600392f2860b001c30c42f5800e2472177c007077505d6003817485db001c4b942eb800e38ea0e5c00703950b8e00393d2859f001c6c642cb800e38f2158c0072881003e003800e8537001caa54299800e517a14bc00727bd0a4e00387a48507001c4f5411d800e0472088c007022109fe0038aae84f3001c540426f800e2b92135c007162d098e0038b0884ab001c58f424f800e2b52124c00715e508f6003863a8453001c54c421f800e2b0a108c57f0422022452f843703dd03761f3833101ba2cd210ecfd11a02403c5ee4219970a23243724215907646741768bdf0275084e23b8928803b101c044821105620072108c1f301124e2ca2583d905360d1403c8435090200720f9c4990df615820f8c08907b2503c52f853f03df10ec14f41db8a7e0a7a062c237018902c600380b0839b10848c541c9969608120e2c32f19da06341aa41bf86b61daa0d0c6ef1c05067e5a58c170842257c3f04193800e2bcc54083b718da3f520bdc64302f61e820c3c1db1625060e4bf8c17268231543ed817b931239044bf8c17130231c43de86ed083105be011801482b314cc3944153884217ca09ec0c104ce03fc305413ba2da110207fc26716ee03ea071c6cd0e6e20141948c330f1614ec3f740c791761a0a047c08f005102de1f780e3166902c60208b10811305c441e808880fb01f43ce40a38082023e61c8087a23a2af2040c7a10c0e01f6527898080d710d42d2404787fa0202014c0071621005e5628a6f12ee2ada003c017082e005c207806b000e0594060808703c200a403e86ff21a20504023865f0a961d3c0fd82f904461234201921907f61c640818091168615746b389a3134e114c0d28919173a39042d0906d17f21a0c0c48b64808f005c0148087000e01f40a0804703c1021e2078e6901fd00a60058007802e001c014840f1cd100a600b80070052084c063806b15262c4c1c981f28053084c4058218802f00a400b80870ffe061a043c017005201ac0f0813b00fa1bfc04780870c8603ec2b981970cf60ffc3ea858d1e1a268430e9514802f00a403580170ffe002c03e80b10145005e01480c103c204ec03e8141002e02da09dc00b005301ac014813d10161c247bc813b0532054c796415594462de209dc02910161c247bc806b027608b4796413b805204f440587091ef23a34063800900d604ec01d8c6f04d62af43d18981102e24a454995bd20361984567413b827600a20a9d465205904ee09e880b0e123de4035813a827b202c0358bed26623ca461b413ba8ca2c4a089d02b126103be07d85730b36030205bc00700d6197c0cb406b81de001c03581e104aa17e41248c3707fe143c28c8bcf001501ae003800b000e044c06081410f7601ac03f86c902060724174865e80d701ac00382670226030407d80b7022b52a40814113800e055400540ff800e103c12440b780d6001c060826701f605044918c51134633fc0fd80b70cbd01ae03580ef86521c24369929110161c2449285152371033630d879c818f202c29e871119aa152c684408194be119a035c00700d6103c124800b0102031a035c00700d6033202dc0c1065e029c076846b097a016ca9d820303f6376c21081f0819b001c0058087800e021c0f08141019a03040cb80170cbd03360038087032e001c0f0808f0c861bfc0a083ff05de1632043c00702aa030412681e1015a0504043807f002e197c0fd90a51346246445c80cd0246))))) (q (q (q (ReplayFast.packedGroup 6 0x26046568c711226388c78b8bb10bfa140452b40a380320104051800a81cb19a49e140a380320104014801909ea201421c80a2804b2ad40128a6e818b26044bf911d19021422043c8b9195a0d6427740718d8a160483584c10b1501a690695e2809f0fdc3d1403d865e160a00ec29b0fbd006601e8019003a01a4005401d8652007400540439772241201ec75b009e0954038803d0d4e09ba01ec04f04aa01c432180190d8a1e844c3897f1a2e305c5a58c8118aa1f7438c803d008609247b7920080870154114824f14aa1b1468590ab08fa34bc25182a900f2326c34b848d21d209e42f481df01ea010c0a8403d883629543628329075e0a6c9c5808703260eac01e408794aa0ebc36288d71d36161a038c04f0032021c0388069005101c60388028810f013c12a80190f4225fc60b808704a601a4072821e810f101c52a86c506520ebc00e8481010e092467f8541043d021e6858a490a7e05ac00a404f80321a743ad8139009e1e844c0811315ce27bc527404f8032013c043806902721b140628b1302971e840b78ade818b342c1e98a5f05fe026422780c48273013c00c86c514aa1e844c08c7100d2021c9c587bd0dda112c2c0906b1a16297c69781f704f9044e4c48e4112fe305c32187dd05e2381409c40e5880e03942258ce309021502072c6c507a62412043c019009e01a43d080871e5901a63fa898d2141013e00c8069030e1e844c48e4112fe305c19486c5030601c402780d11c0613ac37682af083218f457680c59a16102452f801502ee0a7c25d83b90a1e08f2038c72f0dee0e1c30b90a080d30ca400c86c514aa0ebc1c587a1130225fc6388b4b00d22ac488e8ac527161ef437685811e020d14817858502da106c3bf80d280d31e8452a86c50306120400e804f02e217042a084bb0b1e01a2027c7530f410076362872f00e1006600c801d04a6013c05681e10182002c08881fb02ae03144d189a1134e246463892ef1c821ef43e083e107da052a062c1fb0dee044403f8e11065e37fc05b80e5018a03ec18f825d1af503962b686430fba0bc438c86e309b20f7c2fe8113121d03162048089018a0ff49c582c908461cd40ed40c58812084406283210a7d013e00e8019009e2b9c12a89ef156252943d08523130226247018c75184e39040bd404f803200740ec80e5053209fc131822900521e844bf8c171c220a0c5a58987172232143ad86f70c360cbc118947f10de490c9ad841b108621944128841029a22b447988630e323b1c027908900ba1ab422089af099656b430a40e5803200740ec87a1130231c46138cad0eb6380c5fa84eb0f820f840f980e50f5a2a8c31e86431552102406240e5930231c43e083e10586309c5fa89891c821d6c7a4814b01c907ce3d0898118e21f0470182c312fe305c4c48e41010638146138bf5130e2e446428253150e0d8c54e8f4914ae141c9a285970b421e3c0708351243e243a0ecc75b154209bc4e78add15161e7c4c0898712fe26246388c85182e2d2c7208f491c22510c7c3886f118a4d6c421882d062621e41308e03268a04a40ec401d803200740f080c1015a07cc00583290222055c36986f7065e092c11280fb04ce0c7c40887dd04bb106c38c814c84971d6c1258a4f1341092e32187dd08321c64279893a844b1bdc204821107c24e2c41885610406146434d4211881202240628fc5086e14fc1258a5f0e6a0c1a0f9c111015a1b4c0fd912f04061fdc005401d80320074573825513de2ac489087a1158a26044c48c2718e24bbc72082eb0f8205ee16183e11626052e3ad8a570a0a141c33c85970c7a15a42b680c4803b00640a587a1003a034419486d30eb605ec01484eb01ca2a8a0bdc7a11302309c30089891c8225fc6408c1718e21d6c37b861b02f6098c12482b10526333c17883790a2d05ee04487c108320f8431e8fc5081603120b7c4eb15d9052e00e8019029603420a6c0890a261b9437182c907f60a8421d83fd02dd052e19486d30f42052c01489891c8225fc60b875b0dee186c2048089083218f406284bb053e143c9c5414b931239044bf8c17130231c4194875b03061ef420486ed0f8210641f0863d018a2aa4072c98118e21ef43e082c312fe305c4c48e410106381461392ef16062fd452b8507268a3e1c2d080e1121d0316044808f853e10d421d83450b4d007600e808f1551007600c86f70da6590c8a34019803202b4062825303f601fc0f080e501f6099c00586f70296268c0818c511b9e4814793801d0e32120416440e583f601fc0058165020602b40ab81110eb60844321832f0296268c4d089a701ca374c6e78c711226388c7208b791e922ec412e8429084e295c3c7850510da05320a5c6f70fba08943f040c583c2052c062800a82970ca4369811103f644744d0817b01f635ec0a5800a82f707ec005857f0da61bdc8a38f010b02127c14583af0c7a190c24085c2803300640bd87a103e62c2c57a8a9b13de0fdc56b41f38032094c0bd87a1063225fc60b81f315521e844bf8c17130e2e445818e1115260b346ff853708ee2bb20f9c6f7054e101c00e81f3051a0d6e24080788633271c55d8ab7150e0fdc559417b8032094c0bd8ab1153a0c64554417b803205ec54d8ad704aa1e7c4c08c711e922624720897f1696261c68b89ef0eb61ef45d88a571a36) (ReplayFast.packedGroup 6 0x2a9c5368aab196e01743cf8c1d0852109c326898712fe2624421884b1d1e2e4460b8caf10662f7c35085d700a2110433b80c586fa04d205ac019060a093401180b508021e844c48e4112fe32045a58c17130231c43038f49018a309408b8a7928764c4c08c40c58032181c5828a7d0c122bbc708832f021a37fc6ce831b06720e0a05ac019060a09340118401018a181c3d0898112fe31c460b8f49016a30949298117262637fc8cb8a58822f1e844bf8c17130e3a3c38d8c1d04b6109c0b540b58032008c20087a1130231c47a489891c8225fc60b8607160a3e1c708832f1bfe2c3443280b3105e1ef428289f70812023a059c3ed0f7e0b045be408f89f64e2c3de86ed0a0a02cc33c80790c7a05c4047406d949e2b82018c4090b99008e0188023050609fc131822905561e7c4c0897f16963204197823128fe0e0c0da8117028601b412485730ca2084a036c02304fe0cbc00c80310556098c3cf8981022e050c7b68229130e2e441358029033225fc5a58231070651fc0da89891c823a3c40b8283024616fc0a883b5000e1eac1f08f63226602d4036917e82a316fc0a181b504fe0cbc00c826b0506048c10f890702a207141f28bd3040e44cc05a862482a3107414188dd02a2153c1f84151883a0a0c37a882f089a149c511411784fe0aac114801904c61e7c4c38b9104d600a40cc832f12fe2d2c118838328fe06d460b8981102e0a0c18282f51c224c4c7b18dd910ca1a1440a80b519da024483e4023824600c40a6822d028609b400c81510306276c548832f0f3e448c128897f1312380c63a81a1118a2aec5a58e410dda0f84581800715d6188445d8d00800f079c21889490cd21fe49dc86b503ba045c01181cf1fba28e42b28cd7000e05a42728078830700c4091814d045a05440a187d904da1e7c7018c750342261c4bf89890de20fbc1f38e8f17222d2c6408e410306181c41f8065105e237c479826903262f4c546832f046251fc310844124ae10aa0c1c03104da1e7c4c48e4112fe2d2c4c38b911302244c091814d045a050c0a88c7507de380c37881a10b7e181c5e98065107620bc4848269065e3d8c7b686210af2189405dc4dd10ca181405d91c882a3048c0a6826d00322c144f18a950f3e0cbc462823128fe261c4bf89891c0609445c88b4b1c820e0c08281b502a2182433c850514ad05464f18143024616fc03e8ae1042e17a463085df094618f433486ad0cfa19e416e8529121d053600c830504da00640a689c321e62a9c5558a85196e01747f38c1d0462193c3268981130e2624213884b10ca31c47478b911c822f7c892825b088220bc2ae952c829b09b40a6816d0e3632dc0a8416d95220cbc3cf839704a225fc4628c171bfe494c0d08a5882a309b43cf871b183a26044c3897f131201746388e8f1722305c720864f0c9a3d24612825b0c0e0854490414d84da006458289e3152a1e7c197823128fe26044c3897f131223141288429084e31c45c88c171c821fac4878865023620ba068c97f182e00640a8403182460064004814d028608b40b6828304c609ac3cf832f130225fc4c48f6d184e2d2c6408e41006210c40c180d10ada434c4948bd30c42188c31341838286060c1249205049d060e135857f0bd2093c728863d0bbe1fe408b86b5005100c600c826b04c61e7c4c48e4112fe2d2c4c0881702860cbc7b68283024600c410f85bf030609bc2b690d312522f4c310862683070064197826b0286048c2bf85e9049e0bb47288bd30d06188431e84870bbe030c487417793da312a0b6c16d076a053411681430012093409181770c0e1e844c0898712fe26246388d1717222d2c6408e411e921ef45d887c117a61bbc0328823107620bc41688eb11e6242443b8837009a061c068818310d62b240c9c63f17fa3f420c3c7a11302244c613856d273a0d2c2cb8c9f055a13720c1c5bf17a6164c4358acd04d205ee220832f0c4208e44214177829a050c0b6822d0012048c00c8b0513c60cbc3d08081130225fc4c480d118e22d2c6408e4103f23d243de8bb10f821884568920515de085c0b782dd239219a4622416f940619041e6890f268a20ba0b6c14d045a050c09180310b7e3a3411681430012006430387a11c0626044bf898918e2244c88e8b4b1c823d245d89583157618845e986ef1eda0194417890910ca187c26e91c90af60d4a0a6c24d029a04e4127414d80320c14004824d029a43cc5538aab00ba1e7c60e898712fe3a3c60b86a1153d05ae4178a33037d053600c814d0609054630488a6829b00243038123029a1e844c08c711e922624720897f182e30949298151262637fc487811b14b105463d089891c8225fc60b89871d1e1c6c60e825b0719053600480190f4226046388f49131239044bf8c170c0e048c5828e111bfe3e1c487811b14622482062c019060a00240a680c50536098c60e826a829b002400c8aa71556452c54e40c580320c1400491210c0e1e8455d8abf1302261c4bf89890e3630746388e8f182e3904128825b184a0e32018c0c504c6092431f8031049d0316062879c8273098c00c826b060a1e741768175067e261c1cc897e8033002400c40a38f121aaa00cc01901460d3a07acb0313be2bb4567804f1525028e05180b10031028e3ad80190286010427a80a313be2bb431f85730f42)) (q (ReplayFast.packedGroup 6 0x181c0a187bd0dda02fc012843123a601b404291f115be1d0410c40bf80321ef4376857f017e546c5d1874119de1b943cc863d03fe032c7b3892f0bc902fe2bf8143120a019c00985a9093a396c29684c681031e844c08c71184a050c7a489891c8225fc640911d12261ef437686ef017e20b4438821c80bf02cc11680230246002404086070f42017c062c019130231c47a489891c822b443048bb10f7a420452b40818046048c059822d0102021600c80090f422604638822d184a050c7a489891c8225fc5a5911d0c0e008c3de86ef105e031416e80850cd222ec341855d2076042c55940c597a621941e6867d17fa06aa040c019028600243d0898118e23d244c48e4112fe2d2c303812315a202045d887bd065e2b843e086210bd215fc0b782dd00ad017e0a187a1130231c47a489891c8225fc640911d17621ef437680bf0c7e3f4402f8bfc817f2bb40098ab681772fd44e740b3801202cc00c83050f4226044c3897f131232b46388e8f182e390405d89c315563fdc78b82f1153e32ac4f080b50de21efc15d8d72817702cc01180bf00321e844c48caf296625fc5a58c17130231c4182869d017600643d0897f19022d2c60b8a7d0c122bbc197924310de3f540ac87dc817f00643d08981102e0c14692897f1696305c63880bb016600643d0830502460342059c0090166006418280bf150a0064555879f131239044bf8c17130e3a3c4c08c7113862a7c9898dff0aba1a7c05a952b18e902fe3d080c500320c144c0897f131231c460b8b4b195e52cc05d80be81af10244828435177102fe06280b302922624657897f182e52cc00c8e41169626046388023023a0c1434e9497152a3d24197924310de23145138b0d08361ef43768a57240e046c0e880be818b02cc00c83050f42048c4c0897f131231c440b8c171696390469280bb00322a547a4832f118a37fc92189210236020c48740b3801209340118019060a02cc4e18aab0f4226044c3897f131231c47478c171c8237fc9299313108622b44d98a9d153e15744fb80a30e322aa44a583868167006418287a1130225fc6388817182e2d2c69280b301774c4c4378c251e9202d69298865232e20ba059c0231302205c69289891c82447463880190d3a2afc7a48113065e2c3420480b30f7a023c52b4051984a014200ec79f12fe305c17a801d04a9028e15e812f0ed50276378809d0ec901468cb803d068205aa01ecc25232e3d2441740358cb610943f040238032008c01a828304fe098c13c826b0f3a0e6c4c0897f184e205c5a5832f00a208a4118803d26b6042408380a304aa050c8f8826f042e02ec10f8907016902ee00c8594816b0cbc3ce898105060e6c4bf8b4b04624d6c0848107014609540a18f6d28fe262472089871d1e205c6aa841d017623742a78a230d062054092915681471e744bf8c17130e2e447008e1108aa285a028c03504fe0cbc00c826304d6008c3ce89891c8232bc4bf8c811696261c5c88e8f1302233c40b8c2704f20a0c1268051028647c47308f6d04de092405180b5043e10c406282bd0aba093a062c0291eca06640d940b5865e0e6c1f19261238a0b0410482b3031e205451183be814709240a1824d073609ac1318283016a341491d81d7038a1914320855d01ae1f5c25980a2816b050c126832f073609ac131828300ba03147b180b50a9e456c7bf874a816b20fc41d88910169031613582830e3200a479a819911ba266c42840518032098c135879d131232bc4bf8c17130e2e44747827f07360c1417a81750272380421484271c22175c324884b0cee20dc5ef8051018a110205dc39b1aaa0a0c4aa8a4b0dea251a02ec64503aa32ac127403580ba008c2008019006a270c1168aa714da2aac5588a851fce380433f823112fe193c326878f0f222d2c43f8a16806b01740118401003204640a180bb152229e401a9123130225fc63a8abb184e320458183e1086247c4730894915ba2bac51285948177008c02e81190286045c200879f0342380c63a8981130e25fc4c486f107de244c5c88b4b1c82181c5e98065107620bc4848269065e3d8c7b686210af202ec40c4119822e100400c8305029a05b472a871b1c0230743038981130e193c326842718e23a3c1288865184a096c4174117880200644f18a9514fa1e7c4628981130e09446388d170f7a295c283850520da2b4205ac20d165a206202ec05d045a050c1268023080202d408b86070f4226044c3897f131231c440b8913223a2e446408e411e9230943de8bd30dde20fc0328823107620bc448890910ee08745758269065e3d8c7b68579041a137464f8358822f02d402e8143045a1f640118401022e1e8453c831d1302261c4bf8989065e1bc43778c711d1e2d2c7208f4917a618845f48a591efe45b456641178c0e16fc05a805d028608b4126802308021e7c0d08e0318ea26044c3897f13121bc41f783e7102e3a3c68b8b91169639045e9882f105a20fc0328835115e23bc13488711a7a2244475818702f615748b6903110d61a0c1708235009a1aa4106812d259102d602e8143045a008c200801913c629f419787a11302261c4bf898918e2205c5278d17190239047a48bb10f7a560c5708e610dda085c5688a57120a4d1428285071cb6135c101812d06b1017612680230802006418280b521e6) (q (ReplayFast.packedGroup 6 0x2dc01e8de7027900be00c81e102c60502012c019000601340cb8043018200940f08141005e017c060810301da0ba432e405f8006044400c81e10282040c2ae82e91d9e1bb400592070a7e0e3a017c0190006050438c8b7f02060ba401791ff07fa05c47e28045aa52011202dc0e10f822cd44ca87931232352a026c0030222010c060801903c205040568157009a03ec133832f01fe0c7c05b8811084e10a407381d31bf60fb446e404d804a1b2400180430182006408e81e1028202b4026805f02060ba4204805a80bf000c08880ad0032078417281fb0282040c174800b0756090423c853f071e1bb48818334809b1b2405687191d3628940264043800600640f081410206019c07d8267128a000c02181110032050408181e100ce002c13381970aba047405681570e3201bc02f814917f2074c49c81d108b23262037c3fd27162d7c8ff849f13f1019e00c8003028200940818043032e157408e81e100ce002c24480d680cf000c00c81e10afe0504081855d015a055c088871916fe035c03389050c8612f49e6905509d2074c9fa81d10c55010e00180190282009408181e1015a010c07d8267128a000c0568019004a010c13381e101f61b24081814100be029c0868bf9127a24e46e98c51193221249ad405f800602b400c811103c205042ae815702462fe40e9893b127231c460b8f4901cd010e364838b0282040c2ae81e10222013417281fb09121b241c580d705c6010a026c6c902221c6446b93e5120a089c0fd807b01410096001801903c205040568157022201fc38d802502ca013407d8d7b134626844d28dd31b9e31c474790891e423d24612825b105a20ec51d808d11fa22aa026c019000600940cb816503c2050403f871b023a02b4088805f014e013406080e1065e08c40a48b351bae0f8420d846508c63d0c3b7404d8032000c012804d032d017e2df8019000600940cb814100fe05940f0871b015a055c0888123065e08c41cb8dd70852017c06080b700de41cc0b9864d224a096c531406f84621c6c03789a31342373c63890891bb230948cb868507520312037c71b1c2201bc425803d17be26546e7844080bf0064026c57f0b29009600181e10032050403f802501f6253c0814025849a000c02680c10102029c00180ad01c204440f08019028201fc38d8157065e02dc043907302c2017c327896b132a0092043c111015a0064070832f166a0fb405b81e1028201fc38d815701461bbc8cb8e07284e2654327864d084e24646e78087104a352c5b687d711e604fc50786ae818b1c6c05186ef0ab63b3a051c71b105a20bc41d806f11d2268c6e782d705bd023e19888848103000c088804d018209340f08019028201fc38d80ad02ae048c19780b7020615748398ecf0c9e1bbc37888bb105e1a0c457893f12723a3c60b80a280df37fc9898e1110c9013600181e10032050403f81032462000c03f80190282040c2ae824d03c21c6c056815702220134053806f03f6037488e896913420a3c15e825b233e28ca037c003009a029c0888019028201fc081800b0aba15fc12681e10e3602b40ab832f00be37fc9898e110fba1f7c42185d712d625a44b888b918e2390470c8c25011e20b2026c00303c200640a0807f0e3602b4088804d05ca07ea026c003015a0cbc09181110032050403f8103001615742bf8593049a078438d815700be37fc9898e110fba1f7c41288430bae23ac419896b12d225c40268b9d18e23904047886a80bf0504081855d02ae04444d189a1134a374c6388e8f010a3d24612828f04b628ca011c7a1131232bc4c38c85130231c402f804b004604dc3e0402392fe305c32c804b0342008c417897f182e261c642834110ca1f7c8ce862c80471e844c48caf0cb6008a036caef12ee29f202fc6f1061e1efc15f8fce80a327849ab4025a6260142011d13d24d9000e00c802504d6002402f8143000609243d0863f00d9000e02f814300460024012827f065e006413582830d3a16fc0408279000626044c3897f1312309c7478d17169639048f8805d049e0bb491d808500de08a414b804b016602fe2a78c8a816721ac47288eb108637cc032406f865e050c61391f1049e021402e88170b7e1a74126830b0cd201bc320884b11262f7c12c8683025204b49ad8ced03ca08ea037c32f049e021491d908100de32aa042cf3524a901be1278283010a1484167806e810b212c43288e9105e21ac15e81290e32140c9ad408180be050c012827f065e008c004801904d60a0c091824f0f3a0bb44c0898712fe26246138e8f16963904040826f068e17d45e986830c4214e2040c24f0afe17a402b84331bc618f4037cf670051017e0048025003209ac02f82b10f4201b64c48e4117f2093a02fc019060a009413f832f00460024135869d0b7e017c13c8003130e25fc7478d17182e2d2c92993131bfe212c4218bdf115a093c176857d04b208a4051871927ca089c9ad837f02521a845b5405f8b7e0064182802300120094135827f0d3a048c127879d05da261c4bf8d17182e494c9898dff109620dc5ef8259009a3a644bf8c171bfe494c091805f00de09ba02fc4090bd2067c10f80672a7615bc0bb84ab1771009601180b3045a00243d08607004a020406240258032002402f8023016608b43d089891c82260488e8c71184e) (ReplayFast.packedGroup 6 0x210c4258001020e15b44d985cf0e51025e1f48a56811f000c046800d0f3e25fc5a5898118e2309c00c875b028a023c8ca87c10f7a15b41f484a50ebe33ea047cadd257e5892046c003081200343cf8989195e25fc60b801900721a2431e808d2966023c04b840d0146380c376809c8147000c010821b125a48647cb80fd09750276001807308124a2421a87fc812f47fc03280ed047a198a047c97f182e531c5818a4721310236001811d130231c41d08d33010e01cc20680f303be50048d04087810e47fc03240879296016a01ec07723fe108c94440398f3e25fc5a58c1700321d6c01c80030032051401e4081a98604cc250403d8f3e25fc60b8fa7169626046389195007901ee21a928880df30bc033c97f1696305c4c084210d71019600180770812108cac892890a7e00841388d190549016e001939f00f208f41118003038e0dc201cc525185e00e201ecc2f1c22219465188a3040a00f2006c79f001a00ac4c48caf195a015ea598043800a1542006c02b0f3e26247208caf12fe305c4c08c7100320034a598acd00862c148cf804d834e2fe2021c79f12fe305c00c800d185e2d2c3ad85250073193419b85eb16850036015879f131232bc4bf8b4b182e26042df801929660134029800d0072291c021405392fe305c028842123250146001839f04420db407c91ff012d0136001879f12fe2d2c60b89810b7e1d6c0a2800d0072010e3cf897f182e3e9c4c38c85130231c48ca8c2f1c2221944218ca3111a228c456803d00963b1c115804307d231d2021c005041e45f201ec97f169626044678c71171206bc19b842101420f1415b805280730814544401980321e7c0018abb284a380455f8145063100663cf8019000a2ad44c48e4112fe305c4c08c71184e271c55d8e0318ea38141618039157e465c517818d0316166c75386830f1e15742984039800a2aec708875b0063018c7c38842805f486404994bc8033000c55d879f12fe305c708802b14de261c6428ab3003230743ef87e1157e1c9c327814510862a1c4568025809608c47634019805629bc3cf897f182e261c747898118e2271c55d8019157e157470086a1004a4534327804b0eb202d2015c003074217a409040258e36027200cc00315761e7c4bf8c171c2226246578987190a1d6c0a28a87009601448bb82311665004ea1d8524801b02f411b80a0801300143e089bd24b1001e24c853f006100161a480038012000c0058025000a1d040a18003022200640a0800701820034085863d09e624ec1a6400d804a050c0018007018215b40888019028202b40ab81fb03620cc488e83e72cea44bc04789951186248c49d805b03d2036c48c831502062f4c3108597091e1892003c025000a000c08880190282040c2ae80070216004c31e8ff0800f000c00c8141000a040c2ae80250286044405681fb0662447404788c31276035492580fb19de001c0538bf90d0618f4092920b1ecd001e4b3857f028617a405c8c4b00ae127c1858433215e0d541e8805503be366a002c00300fe00940a18019028202b40ab8111005e030401583b50016001407d82671d26001c5bb83d4800f099c07d80c10ada04440ab8d9101de59e45b680071c463e94491893b09fe06142388e6b06660e8a003c6ef0de201944758495001a31ec6498038800b00942df802b0862050c001802f018215b4088801900fe05040568157000a059400380a71a96245448d8c2712322f14747893b132a2f4c3de803d0dda23bc13481e70cd21fe435a81a510ca0c34117813a800f000c0128431022202b41978247009a000c0a1856d144a00640488111120a1e6483c8043091a2cda002c0250286000c01780c10ada044400c807f028202b4126832f000a029c23a91a900b6352c34383ed122a309c3eb820d169624ec083888b0c422f4c3a88842800b000c0888019005e0304056802b004a0cbc05b824d0862050c0a083ab0206019c00380eb07c21bbc418800509d9019e376870123fe1ef49c581df132e1184747805f861235ca021c00703ce4e2c51a928a805700940a18003005e03042b68111003201fc0a080ad02ae07ec0ce8331223a0f9c897808f2cea26544c780b712d2036c342868717fe0fcc40a88a500860594105802b0782096c0af8a4a8087000c0ab807f0d0e1a144108891102a0444056911d12d200640a0824d06021f5c15c82b30eda533c2aa8a22805f000c00c8141004a050c03f8043005e03ec7498102809b25242d6896e805f000c0058003015a00942bf8019028216542bf8905093a171c236832f0862164c08881570206157402687190d6a1d54886802f0dda1bc472d8693040609d413b883107c20fbc230806503a206f447586830bca125c69d893c809b2e143fc80150c7a402c0f34043804a050c001811100fe02b40fd911d1246010c07d92050205010e0018111003200940a1819d132a22e405681fb011e035488e88c300fe0504005804d0bd202e46258043093e0d540b280552b5608c408280aa809b040c2ae8331022244744618969010a253449d88f7011e0f9c0ab80a7238a2f4c3418621025a049442584d501561a940f1404399de15fc3cc83ab0bd202e418b866d093e1ad40ff83d114721baa017c6ef0ab23b3a012c019000607840a080ad02ae044402180c1004a099c017832f05b6)))) (q (q (ReplayFast.packedGroup 6 0x39c0178699040603c400b846f0f3e26046388021015a032c3e082c313123904657897f19022d2c07b8be5012652cc55e84fb01862bb4024924b0155030e19b862107d620bc2368bb9097a136406d863d079a030c2f240db866e0fac489860301b617f40a383bd0f1e08cc42640cb82fa1d0437280cb05f6469c92f40ad8042005c3cf80ad0246174418240ad931232bc00b80ac81cf000c34a858104360386423800281b7280c33c88dd15a1008600b80010f3e25fc0108e028147000c20391ff01f216ec24e88468043000c0a18305080e305c376809b0146036c010821b04e248645de8fb70c922bb40cf8abc81b7000c3768143060a101c017869904463edc3248aed01b60a1c2dd40db8006024c5f2845f1771028e001840708de1a5434985811dea088c10d849f2432024c25a84811b6e034c2db80db0201026e00184070146026c0668eb3005d0336001840705f22f941ad85ba8137000c20386950d26160477a82fd0436472c0498481226a36dc2564017800600043628017247e026c00ec0690d8a007204dce030002026c36280170eb61a743768693091a033206cc00300d21b1404cca25013103363cf92e30199026e701879f1302309c00b800101b21b143768693091a508c00186c5247e102c0348099a48a4b1a038c0050f3e26046138c75137a1682034c0030d8a13141428221116a43fc67140178006000452a939f0d8a013c03c80f9125a11bc00b801d900a0c0c1e78244802f1e7c4bf8c81182e000491e800301ba29549cf86c5009e01e407c892d08de160490c91351b6e005c00186c50b02486489a80f1009e295403c80f9020200742db819501a6047c04d809900e21c64034851e81bb000c52a939f0d8a013c03c80f9125a03c423784810b7609cc2db849d0742486425a810101a6036e2ec92c681b31b1402787f5147a14d206bc2f71f6503463cf897f1696305c0688000811f273c04740bd80021a7458c80bd157d034634e80bc819b044c57340cb800615fc75986e5108e0bec9e640bd866e054a047cae7011e2ad2056d4b3013b32b404e40a3880e01dc24c815c813b010c182408f8cae2b82027d35f000500765418cff14e9000600e8001009e027410f827904c609ac3d389891c8225fc5a589810506050c051826f0ada0d5c5e980d9066e3db42e78621011e107442540a384c61e9c4bf8c810286093c90282170052000c0cc80d6813b000c00e879f130231c4000814301a21ef4376804f01da262465794b31c8225fc5a589871a2e309c3e082c3016e46540668bd3034220bc04e8091019602f491f8bf90aba492c31e80ad144a17742518a39099e1354246804b179e2a4a04ec003003a1e7c4c08c710002050c613804f01a21ef43e082c3016e46544c48caf296625fc06681a1105e0f843768e411696261c747822126fa028c1968bf90aba027206bc0510f3202442c0921881a3000c2c9804f003a1e7c4c48caf296639044bf8c811696261c68b8e8f130231c400081430f7a1f0437683e1058603445e986ef01ae02442c0921901b606e44b381810a120124417924b0159036e3de86ef157a2a4c567903b14f6465419b804b010a1884059c0b309a9035e001940104420e7c72d837681a300743cf898118e21ef43e082c3009e262465794b3157e2b4453e9195161a295c02885050a0e53c454a40cd984e2b842b6875f0b2d02b651183b2815718245778d7914f9013e055801d04d6087c09180010286013c137800f06ae261c4bf89891d1e2d2c7208bd3066e093c31082ed0d0602140c4890e809f000c055826305060e9401582290492013c12740ab8156048c00e800102861e7c4c0898712fe26246138c711a2e2d2c72080ad0f7a02e40d086f1016e032e8ca8bd3017a33dc2ae8de3018b1a0c32288ba817b2b344e58a89066e20bc0aa40b993c601f457040b7938e2afc55a9197001102b6001801d0f3e260463880ab01220e8400192bb0f7a1f0437683e10b020b52055c0030f3e2604638812304420e943de86ed0d32123400081430f3e2604613808d000600040a1801d0f3e26041108c710f7a1bb405189891c8225fc5a589871d1e1f048ca83e107d24df4a00832d01aa4e744e78ae10c6e1884042816e81472b1c2b68256813b02141e6401d8002010400e8028811f0cdc7f0838102121e22046d101156900e60208a92803b00040208b030006000400e8145008200ec3d1897f16962af453d8a9315da0cdc2c1401d800605140008041003a00ac07a401d800201043ad81430f4626046138adf17b601f200cc0030dee0fec37192190f32102ca618270802309bc06682548003000400e8001043e000c13181450452095400781c912fd00060088001060900460018001158a2c2c3ad814515360064573833713de1e7ca3f8c751c06261c4c4841d083e0fac1f48b911c82295c28285070cf233ec00883248033000c0a2875b16162a6c118833713de1e7ca3f897f083a107c5a58c810156006457a810f1456280200ccb0b15361e7c4c38d17190a08c40158a8315ae06b4144804b05724b2c18940018072000400c87a112fe305c1e440398032316c01c40678c02273a017c003093e1274347802e801b000c6718ef4800316fc00c879f130225fc6388c171696003404681cd011e1a2432a83371686490c82c806720de) (ReplayFast.packedGroup 6 0x7e001808905463f1495e86fb05a1005e0018001067a0fe41d092710a5612c41b5807501d2005c0a1828118ba10c400f8cfd03ba0b1c23040178006005c0008ce704de0e8419e83f906d603541ab8030802f005c01a8123060a17443ce403580060e84000833d07f20dac29580e924e2117c258807706d2126c205848b060a04748d093a703ba4ed43ce801508c625fc27084b90c25005e00183a100020cf41fc836b01aa339c3ad80310f3a26046568c27002e49644e740318006000419e852b08161e62017c005010600041da80311609005e03e804315cd004e001840907f20cf40f840018002005c7e980170002023c0008017005e01940368013028615b41698123006a014c3ce8cfb1bc615747338f09068e262401686450de20fac72080c6806b050c2b6875b19f600b403e402f802e004c0a18001005601b41c98a8d0c7e378c01c8a94802f000c00981430002005c017803d006a15b4110879d19f626042469232805f005c0098143005e000c137856d04420d5c00780d51302545c12b8701005100be00180130286005c01782210246399c05c879d0dda1bbc378898113121a646138c711c82123404687c107c20faca0080d524b2273c31b80c51f3100be001801301c6051200bc003074a01446fa80008027005c009802f00020b4c030805280db0e4c544406587262a2a030c08f1b6a1e744c0897f1b56309c6388c1701760bda029c3931529005e00980011fa6004c000808f0002004c017802b060a1e744c0898712fe31c468b8c1705a630bc00b9195233e463467580b4802f18247d94013800600bc0008389023a004c23786c9098a3a0c1108bb7002e0084659851b08fe01e49cf84e706464abc2314013805e0c1400080130f3a25fc60b86890c92014c1ca8a7480a7000c01783050002004c1c4803d0f3a25fc60b86890c862604638822100a650243de80870dda01d403980810d31014e01783050f3a25fc60b89871d1e09340288053015e2afa009c02f060a01843ce897f182e51cc009842101090186001802f060a1e74a048cdd000600bc1d2879d060a025c0369409081225fc60b86890c7a088434c94c300c201944ce829f286e545a04bc263053605d2030c02f0f3a0c143719408805f018400082d3005e1e746da897f182e0e4ca914093890216da017c0030002018401783890d8a4aec04c408f872608a2030c069005d00f61ca8278805f000c0178001072605141144035872a29ca017c00100b236d4030875b006a01640008fd30f3a260463889891c8236d409182d312fe305c617919500263e9c708890f02360e2401e8003080e03dc1b68223050e000c0178273081a0032042c001284a2adc559926d06ea3c6a030c79d195a1744021839d137d00f64c08c2700ce31c48ca8060806b000402c8fd302461e746da85d100b200047e9879d005600d46d5863d007a5542030c7bd012e1f0202ec0031b6e01cc02d403d800600047e983890dee019402d939f2216086c01e92e480b30514001403d881210d451c8058806b000c000814505a5009e001839f1d21005e00186c90509000600b821f0002009c01e8249006a093c135833700c2000c19b846f0052093c13587a712fe32045a589871d1e050c2b987d90d3a032c37682ed24022e9c6ba808509521cb201ec027002e087c000803d00ba093c135833700c300a43d389891c8225fc5a589871d1e050c3ec869d00de1bb46ba862117a62fa202ec01700c208a401e8001004e087c19b8593049e09ac3d389891c8225fc5a589871a2e3a3c2df814305061a7401582ed04f2021491d804b00ba02fc05940618006005c000802702861314741851b091a0184137856d09fa3482030c46f000500f60008017004e1b14685801d059e34b40724035802e02c4013c017043e000412a802704d60a6c01a8c1904a900d612a806104921e9c4c0897f119e305c5a592db233e00d405090591082022c43b88a90079018661a80030812095492287a7169a337a01ec337015207ac14882b500c2453a013c01704aa1d6c068821e8043000c3648cdd0509005e0018021002e00043d0898112fe26246138c71169632bc720803d0286380c3e086ed0586131405b83eb00de0a7419b8621011e009c5868bd3159e2a4c0648ade811f277c81d80c680df1014001403d8f422604638894b0006005c01087a1131232bc01e94b301da01b41828e4112fe32045a58c17000202f403786731746102492286ba80df1e844bf8c17130231c406b403d802e00843d0806d060a25fc60b898118e20004091803d157a33fc037403d80060e84262811d0f820f8401e807303be468201ec00305e60e84262805b00ee00f421191a103ba0b62036c981184e023c5ed809c809301b458c402f800616ec2db868f093a2f32010c79f130231c44a5879f130231c43de8003015a008400b800108de1e7c4c48e41195e25fc5a5898118e2032c3e083e105860a74017821b04e224b40f685ab0b6252cc55e83eb066e20bc83b863d079a18fc8e48c4515d900be0018017000211bc05680cb053a1e7c4c08c7100421f0416180e713123904657897f1696233c078802f0d32080c02485b9012652cc55e81010186000c90c833707d60b0c41790770c820f3451191c91fc20414173961b01a5024e01581f904f62bb2024c0030002)) (q (ReplayFast.packedGroup 6 0x2a413240178002002c000801303f6005c0008009001a07843ad8643209a1f740e582c30206269c1f58a571c82420200bc00d0012000403f81e10e4e1c9437b805902ca004c00b80c10ada07ec32180431232374c92c8597091a1a6410181fd04623ecc79b85db024e0f2c0d440178002004c0f0807f00320004004800d01f6194c2b98103002e351a00cc00103f600ac0fe8027014d004e000800b003e000400580010032004c0f0807f001a002400080fb0182099c07c8c510229006637b84070142038424e843501e64a22009c0010032004c00540198002002c0008009001a07ec012805902ca078403f875b0dee07f4118842100322d0c6eb89a107120e4463888cf014e465415b87bd14ae13ec02d802900e6023c06980b500f500660128719003100a601a805c804b00040158025014d009e000805902ca0e4403f823103c21d6c2108fe11bae231c6e987250e4e32144d18c2f0116040c4598032804b0004012801f00150096004800100b205941c8807f046207843ad81fb03fa10847f08dd71186231c6e987250e4e31c44678c8513460adc61783130b22040a00bcc510085003e000800a801b00040ab400980020442002c097001900060048029000a000404087990286005c03b80e302b603f400780e9130209244898bdc804702043cc80f100c20424380802523fd004651280c28013002400080050052009c0088143002e0ed47338adf14f60a7463a80370ada037c01680ae801300a4013879f131232bc4c08c71184e00140a18011004606840008431002e0ed473394b30dda1bc463a80af019e00240c5818d0d6a29cc098811301ea06da014c031002e000404e800500523f4c071815b02861e7c4c0891317ba2bb2018c0010102259a014c431002b020403b8949130500460008005086203bc0718077002e0204020803b100a004407e80eb010e02f478785af0375004600288050082000421880ef01c6005c7a180770102119c5e183270376021c04b8fca800b005c0028279007a1e8c4bf82551902004401889770492005401440318002001400b8279006209bc01e87a312fe3204040855f04920ac46d24011802e001413c825505060004131803d0f46261c4bf8b91182e2d2c00882f5067e05d4214809d045208c422a8c910fd607d435640118eb6001401880010052004400f4031800a005c01e803104aa1e9c4bf8c810052000404e801704f200541248977021a101c05282ef020247fc06a8092806300140188028800b0014013c001002e02747e9402380fa2b82002c0491626015c0248b13000a0004040855f0092052a002c005000202042af80270092005c3cf8989195e52cc06e8b0d15da01145498023159d011602280498f3e00144bf8c8100ca012400a8af5002e3984541404980920012032c00500ae0126000923d014900560008007810244d405f82a30486039c00a807706f63f140c880ea800b00140038b12800b0014003879f12fe305c8c9841b0002005c03b809d01de0234163811d0b45001e002830500020204003879900e200143cf897f1902005c02481a1130231c461383b5013a00c403280670f821ef4161800880e3102c05f809d048d01963cf897f182e2b8456e89cf20de39bc60e9313085201944254007800e015e3cf8989195e32b400b8056805f108c380837325820a7c2708178800f00140038593081200043cf8989195e26046388017076a0274087824708f214fc05f82cb2966380c63a86ed058600bc8cb80af00e20604246843d00f205e4211829e805f2624720897f182e3814017400780021e7c4c48caf12fe305c00b809d021e52cc0038ae120de4c4c9298e0510962b74032ca8b002e29cc3cf897f1696261c5c8944319223d8c35686851032041c3514007800211e470186ed002e001c03292a7019902de9c5808101320f5c0b895108107014c369810516b6338c012c097016d00163cf80251c0631d45898b0312fe305c4c48e4101063814000875b076a3e1c4218004804b0094000875b003e01f600b879f131232bca59807c804b045c3ad8acf008a2c4c5818001013a1e7c4bf8c17130e32147088f871bfe210c45680251525045e00b879f131232bca59803115ce32b40008043003d00c6000809d0061011600b8a7a803701dc00d93650089044e03b80e7085e16ca087c42d054203ba084c0810e824d944c140658932120405b806500f1000e2428002820b308c00140a5814a000a067c0cf0005018e1398002800b001403140ff847e000a07cc0050f5903de0028a4081eb258c00140f385f2000a077ccfd000503ae496800281d3303400140e786ce000a072c2fd0005038e62e800281b7225400140d78372000a069d219000503468e5800281933a2400140c7a47e000a062c4c50005030e5c18002817f4e3c00140bda9ca000a05dcce7000502e6a8b8002816f539c00140b5a58a000a059d39f000502c66db8002815f001450940ada51a000a055d2b9000502a67eb800281433acc001409d9e96000a04ccca70005025e07c8002811f03cc001408d968a000a044c3650005021e1b78002810b0dac0014081867a000a03bc3f9000501d61b0800280db0d7c00140658446000a030c21b0005014e110800280730e7c00140358742000a018c003067a091c9c7812a803f000c00f840b1705) (q (ReplayFast.packedGroup 5 0x7840fd81030036007400c80fa803b002c00b84090abe034c06d806b086a1a2c06880730596059a00dc00b01361c048ff80b3012e120407580a28033099c221401780160084062400b8002002c0008017028601fc00c80fb02063a4c0094019800a0004004801300fe006c0b2801702860074060801103fa040c02a8091018e15740728a250f32034c00c80a70096007c37687bd12b62344886401f81ca250494440198002034c0fd81430686048c01a8019007e022403a807903be068c0a781c302fd004603b84311292004200ec0050002004c00b807f00360594118802b0afe259c05380d3072212742e3810301221a4c0e0804b0d2e035c376820300da022403a825f00c622640cd896b00be118200dc001002e01fc00d80fb002600040818e930285006e000800902060144060809d03f6014c01c81430032048c06480ed00361bb438087bd210a02e200dc79901a61a64598847f0eaa177200cc00100260024060855d00321ef4886899513321c7438f89191c82496433c868303121914487401980260034004856d0dda1bc437782570d3224ec24686790d0644043228919117626548ca4017800201fc081801703c248c400940178002002c009800100fe040c0f08017129e03ea00bc0130002001403f801902ca08c404880e503c21c6c20480170036043c08e853f08f20cac017823d033606540f780468037001400080130012003403f810303c21c6c0fd90a5134226944d38c711d1e3904147830d0099005e000802b01ae029c2408391002e043c23c4019801200340098001013a07840298051018201fc0fd90a513421c6c4d18dcf1ec631c44d989ab001231c43de86ed04ad005e00081fb03fa51c2009c00500020502002c001069e00040068009000a030400986c50eb6078400b80fb04ce15ac75080f9261e248c49d891905e2353486f9225013e132414a40178002002400280c1002601a436280db002e00643de89951232440424680ff22690066000801300d21b1402786ed00161fd43978535003628f200bc01300d21b1406d855e800b000400986c5000a295405980eb003a0784078804f00f201a40b280dd002e029c00c80fb020204342e485b7128607ec0ca841b0131006600986c5000a295405980eb01b1005e00080b1017600ac06992e703f603ec25184210129004e000834f002e006400980010012003403b80c10ada02041da81e10c860cec48a898f1272027c3de87c10cfa062c05740198002002c00080170106059405d80a70dee040c025807f0026078432182310722006438c91410fba044c4d18e5b11324c2a00cc0810dc6033c7c28a5f289e) (ReplayFast.packedGroup 3 0xf00160004001802300de47fc04087990286005c087801101c6042c26681691dd9000600081e1001a00240008003010201dc00280fb000e194c2b98013018203dc48c8c511b4a029c01a95cb0109004e0008007000a03ec00180bb014e04344a1841b0029001e00580010012001400180a50dda1c0413380b7083633ca002c00b000e000e00080050026000c16240138016006400b86ed0035000e009800100160064081855d0402005c3a08003003a1bb4380868d003e18f47b38433088e02b4055401f9f7e002200ec00b0032005c00dc0cb00dd0066009800103c207ec18880010026))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h46 h48 h52 h53 h58 h59 h61 h64 h91 h96 h100 h112 h113 h114 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3295,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z840 u113 113),Z3946,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1512,(R (R Z2299 u46 46) u61 61)⟩,⟨⟨(R u7 Z293 7),Z3473,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z999,Z4030,Z999,Z999⟩,(R u65 Z1673 65),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z472,Z3661,Z472,Z472⟩,⟨(R u71 Z1153 71),Z4139,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1915 6),(R u114 Z2785 114)⟩,⟨⟨Z633,Z3859,Z633,Z633⟩,(R (R u27 Z1345 27) u59 59),(R u121 Z2096 121),Z2903⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3325,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u114 Z886 114),(R Z3970 u53 53),(R u114 Z886 114),(R u114 Z886 114)⟩,(R u27 Z1547 27),(R Z2327 u125 125)⟩,⟨⟨Z315,Z3517,Z315,Z315⟩,⟨Z1045,Z4052,Z1045,Z1045⟩,(R Z1741 u100 100),Z2607⟩,⟨⟨(R Z526 u91 91),Z3716,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u96 Z1198 96),Z1958,Z2814⟩,⟨⟨(R u70 Z679 70),Z3882,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1413 96),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3376,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3988,Z931,Z931⟩,(R u96 Z1617 96),(R u48 Z2384 48)⟩,⟨⟨(R u65 Z396 65),Z3572,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),Z4087,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1794 u100 100),(R Z2645 u123 123)⟩,⟨⟨Z562,Z3762,Z562,Z562⟩,(R u121 Z1252 121),(R u71 Z1999 71),Z2843⟩,⟨⟨(R u71 Z721 71),Z3906,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1451 u61 61),Z2181,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3425,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z976 u52 52),Z4010,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1634 96),Z2420⟩,⟨⟨Z437,Z3613,Z437,Z437⟩,⟨(R u7 Z1116 7),Z4119,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1879,Z2742⟩,⟨⟨Z599,Z3823,Z599,Z599⟩,Z1300,Z2040,Z2869⟩,⟨⟨(R Z787 u112 112),(R Z3930 u53 53),(R Z787 u112 112),(R Z787 u112 112)⟩,Z1481,(R Z2220 u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u96 Z3303 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z850,Z3952,Z850,Z850⟩,Z1517,Z2303⟩,⟨⟨(R u7 Z297 7),Z3483,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,(R Z4036 u100 100),Z1003,Z1003⟩,(R u65 Z1684 65),(R (R Z2511 u50 50) u53 53)⟩,⟨⟨(R u27 Z480 27),Z3670,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1163,Z4156,Z1163,Z1163⟩,(R Z1926 u46 46),(R u114 Z2790 114)⟩,⟨⟨(R u6 Z644 6),Z3863,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1375,(R u121 Z2104 121),Z2909⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3333,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z900 27),Z3974,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u27 Z1553 27),Z2362⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3524,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1054 u69 69),(R Z4058 u53 53),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1751,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z532,Z3722,Z532,Z532⟩,(R u96 Z1207 96),(R u7 Z1968 7),(R Z2829 u53 53)⟩,⟨⟨(R u7 Z691 7),Z3886,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1417,Z2150,Z3095⟩⟩,⟨⟨⟨Z141,Z3384,Z141,Z141⟩,⟨(R Z949 u91 91),Z3994,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u96 Z1621 96),(R u48 Z2388 48)⟩,⟨⟨(R u65 Z405 65),Z3578,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),(R Z4103 u100 100),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1800,(R u114 Z2677 114)⟩,⟨⟨Z568,Z3774,Z568,Z568⟩,Z1269,(R u71 Z2004 71),Z2847⟩,⟨⟨(R u71 Z729 71),Z3912,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1459,(R Z2192 u44 44),Z3200⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3434,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z981,Z4014,Z981,Z981⟩,(R u96 Z1638 96),Z2425⟩,⟨⟨Z450,Z3635,Z450,Z450⟩,⟨(R u7 Z1124 7),Z4123,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1884,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z609,Z3827,Z609,Z609⟩,(R Z1317 u122 122),Z2064,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z802 1),Z3934,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1490,Z2253,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z3958,Z872,Z872⟩,(R u96 Z1522 96),Z2311⟩,⟨⟨(R u71 Z303 71),Z3495,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4042,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1698,(R u114 Z2586 114)⟩,⟨⟨(R u27 Z493 27),Z3699,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R Z1184 u32 32),(R Z4160 u53 53),(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u70 Z1941 70),Z2794⟩,⟨⟨(R u70 Z664 70),Z3874,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1383 27),Z2112,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3341,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z907 27),Z3978,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u96 Z1564 96),Z2374⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3548,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1060 6),Z4062,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1763,Z2626⟩,⟨⟨(R Z550 u44 44),Z3737,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u57 Z1223 57),(R u7 Z1976 7),Z2834⟩,⟨⟨(R u7 Z700 7),Z3898,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1421,Z2158,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z164,Z3390,Z164,Z164⟩,⟨Z954,Z3998,Z954,Z954⟩,(R u96 Z1625 96),Z2393⟩,⟨⟨(R u65 Z412 65),Z3593,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1097 70),(R Z4109 u100 100),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1821 u44 44),(R u114 Z2684 114)⟩,⟨⟨Z575,Z3789,Z575,Z575⟩,Z1286,(R u48 Z2016 48),Z2854⟩,⟨⟨Z739,Z3918,Z739,Z739⟩,Z1466,(R Z2196 u59 59),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3441,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z986,(R Z4020 u100 100),Z986,Z986⟩,(R u1 Z1647 1),(R Z2431 u112 112)⟩,⟨⟨Z457,Z3645,Z457,Z457⟩,⟨(R u7 Z1130 7),Z4129,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1892,Z2768⟩,⟨⟨Z616,Z3831,Z616,Z616⟩,(R Z1321 u122 122),(R u57 Z2074 57),Z2890⟩,⟨⟨(R u1 Z811 1),Z3938,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1502 u32 32),(R (R Z2271 u100 100) u112 112),(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3321,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u114 Z878 114),Z3962,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1532,Z2320⟩,⟨⟨(R u71 Z311 71),Z3510,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z4046,Z1037,Z1037⟩,Z1724,(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨Z513,Z3710,Z513,Z513⟩,⟨(R u96 Z1191 96),Z4164,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u70 Z1949 70),Z2806⟩,⟨⟨(R u70 Z673 70),Z3878,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,(R (R Z2139 u44 44) u46 46),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3357,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z916 27),Z3982,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1576,(R Z2379 u112 112)⟩,⟨⟨(R u1 Z377 1),Z3566,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1069 6),Z4081,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1783,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z554,Z3758,Z554,Z554⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z1991 71),Z2838⟩,⟨⟨(R u7 Z706 7),Z3902,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1431,(R Z2167 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3415,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z972,(R Z4006 u53 53),Z972,Z972⟩,(R u96 Z1629 96),Z2399⟩,⟨⟨Z425,Z3602,Z425,Z425⟩,⟨(R u70 Z1103 70),Z4113,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1852,(R Z2698 u100 100)⟩,⟨⟨Z579,Z3811,Z579,Z579⟩,(R Z1293 u58 58),Z2023,Z2858⟩,⟨⟨(R Z760 u32 32),Z3922,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1477 u125 125),Z2205,Z3211⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3469,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z993,Z4026,Z993,Z993⟩,(R u1 Z1655 1),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z466,Z3654,Z466,Z466⟩,⟨(R u71 Z1146 71),(R Z4135 u53 53),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1902 u69 69),Z2781⟩,⟨⟨Z625,Z3840,Z625,Z625⟩,(R u27 Z1334 27),(R u57 Z2081 57),Z2894⟩,⟨⟨(R u65 Z826 65),Z3942,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1508 96),Z2276,(R (R Z3263 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u96 Z3297 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z845,Z3947,Z845,Z845⟩,Z1513,(R (R Z2300 u46 46) u61 61)⟩,⟨⟨(R u7 Z294 7),Z3475,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1000,Z4031,Z1000,Z1000⟩,(R u65 Z1675 65),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z473,Z3663,Z473,Z473⟩,⟨(R u71 Z1155 71),(R Z4153 u53 53),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1918 6),(R u114 Z2786 114)⟩,⟨⟨(R u6 Z635 6),Z3860,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u27 Z1346 27) u59 59),(R u121 Z2098 121),Z2906⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3327,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u114 Z889 114),Z3971,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1549,(R Z2328 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3519,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1048,Z4053,Z1048,Z1048⟩,Z1746,Z2610⟩,⟨⟨Z527,Z3718,Z527,Z527⟩,(R u96 Z1200 96),(R u7 Z1962 7),Z2815⟩,⟨⟨Z682,Z3883,Z682,Z682⟩,(R u96 Z1414 96),Z2144,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3378,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,(R Z3991 u100 100),Z937,Z937⟩,(R u96 Z1618 96),(R u48 Z2385 48)⟩,⟨⟨(R u65 Z399 65),Z3574,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z4088,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1795 u100 100),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z563,Z3763,Z563,Z563⟩,(R u121 Z1260 121),(R u71 Z2000 71),Z2844⟩,⟨⟨(R u71 Z723 71),Z3907,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1453 u61 61),Z2185,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3427,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z977 u52 52),Z4011,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1635 96),Z2421⟩,⟨⟨Z440,Z3620,Z440,Z440⟩,⟨(R u7 Z1118 7),Z4120,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1880,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z601 u5 5),Z3824,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1301,(R (R Z2059 u100 100) u112 112),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z792,Z3931,Z792,Z792⟩,Z1486,(R Z2221 u123 123),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u96 Z3305 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z856,(R Z3955 u100 100),Z856,Z856⟩,(R u96 Z1518 96),Z2304⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3488,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z4037,Z1004,Z1004⟩,(R Z1687 u113 113),(R u114 Z2579 114)⟩,⟨⟨Z481,Z3675,Z481,Z481⟩,⟨Z1167,Z4157,Z1167,Z1167⟩,(R u70 Z1935 70),(R u114 Z2791 114)⟩,⟨⟨(R u6 Z647 6),Z3866,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1377 27),(R u121 Z2106 121),Z2910⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3335,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z902,Z3975,Z902,Z902⟩,(R Z1558 u32 32),Z2363⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3531,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1055 u69 69),Z4059,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1752,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z533,Z3724,Z533,Z533⟩,Z1212,(R u7 Z1971 7),(R Z2830 u53 53)⟩,⟨⟨(R u7 Z694 7),Z3895,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1418 96),Z2152,Z3096⟩⟩,⟨⟨⟨Z161,Z3385,Z161,Z161⟩,⟨(R Z950 u91 91),Z3995,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u96 Z1622 96),(R u48 Z2389 48)⟩,⟨⟨(R u65 Z408 65),Z3579,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1091 70),(R Z4104 u100 100),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1803,Z2678⟩,⟨⟨Z569,Z3784,Z569,Z569⟩,Z1275,Z2005,Z2849⟩,⟨⟨(R u71 Z730 71),(R Z3915 u100 100),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1460,(R (R Z2193 u44 44) u59 59),Z3204⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3436,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z982,Z4015,Z982,Z982⟩,(R u96 Z1639 96),Z2427⟩,⟨⟨Z451,Z3641,Z451,Z451⟩,⟨(R u7 Z1126 7),Z4126,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1886,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z610,Z3828,Z610,Z610⟩,(R Z1318 u122 122),(R u57 Z2067 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z804 1),Z3935,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1491,Z2259,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3318,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z3959,Z873,Z873⟩,(R u96 Z1523 96),Z2313⟩,⟨⟨(R u71 Z308 71),Z3501,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,(R Z4043 u53 53),Z1032,Z1032⟩,Z1704,(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨Z496,Z3701,Z496,Z496⟩,⟨(R Z1187 u32 32),(R Z4161 u53 53),(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u70 Z1944 70),(R u114 Z2796 114)⟩,⟨⟨(R u70 Z667 70),Z3875,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1384 27),Z2117,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3351,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z909 27),Z3979,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u96 Z1569 96),(R Z2376 u112 112)⟩,⟨⟨Z368,Z3550,Z368,Z368⟩,⟨(R u6 Z1063 6),(R Z4078 u100 100),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1768,Z2627⟩,⟨⟨(R Z551 u44 44),Z3739,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u57 Z1225 57),(R u7 Z1977 7),Z2835⟩,⟨⟨(R u7 Z701 7),Z3899,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1425 u91 91),Z2161,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3401,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z956,Z4003,Z956,Z956⟩,(R u96 Z1626 96),Z2394⟩,⟨⟨Z417,Z3596,Z417,Z417⟩,⟨(R u70 Z1099 70),(R Z4110 u100 100),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1823 u44 44) u52 52),(R u114 Z2686 114)⟩,⟨⟨Z576,Z3791,Z576,Z576⟩,Z1290,Z2017,Z2855⟩,⟨⟨(R u48 Z743 48),Z3919,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1468,Z2197,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3443,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z988,Z4021,Z988,Z988⟩,(R u1 Z1649 1),(R Z2432 u112 112)⟩,⟨⟨Z459,Z3651,Z459,Z459⟩,⟨(R u71 Z1139 71),Z4130,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1895,(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z618,Z3833,Z618,Z618⟩,(R u27 Z1327 27),(R u57 Z2076 57),Z2891⟩,⟨⟨Z814,Z3939,Z814,Z814⟩,(R Z1503 u32 32),(R Z2272 u112 112),(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3322,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 Z880 114),Z3967,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1534,(R Z2323 u125 125)⟩,⟨⟨(R u71 Z312 71),Z3512,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,Z4047,Z1039,Z1039⟩,(R u114 Z1725 114),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R Z521 u91 91),Z3712,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1193,Z4165,Z1193,Z1193⟩,(R u70 Z1950 70),Z2811⟩,⟨⟨(R u70 Z674 70),Z3879,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3372,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,Z3983,Z921,Z921⟩,(R Z1586 u91 91),(R Z2381 u112 112)⟩,⟨⟨(R u1 Z379 1),Z3568,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z4084,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1784,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z556,Z3759,Z556,Z556⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z1993 71),Z2839⟩,⟨⟨(R u71 Z714 71),Z3903,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1434,(R Z2168 u122 122),Z3158⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3417,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z973 u52 52),Z4007,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1631 96),Z2401⟩,⟨⟨Z431,Z3603,Z431,Z431⟩,⟨Z1105,Z4114,Z1105,Z1105⟩,Z1857,Z2729⟩,⟨⟨Z580,Z3816,Z580,Z580⟩,(R Z1294 u58 58),(R u48 Z2025 48),Z2859⟩,⟨⟨(R u96 Z768 96),Z3927,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1478 u125 125),Z2214,Z3231⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3470,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z995,(R Z4027 u53 53),Z995,Z995⟩,(R u1 Z1656 1),(R u48 (R (R Z2457 u44 44) u46 46) 48)⟩,⟨⟨Z468,Z3656,Z468,Z468⟩,⟨(R u71 Z1148 71),Z4136,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1905,Z2782⟩,⟨⟨(R Z627 u69 69),Z3841,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1336 27),(R u57 Z2083 57),Z2896⟩,⟨⟨(R u65 Z830 65),Z3943,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1509 96),Z2289,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u96 Z3299 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z846,Z3948,Z846,Z846⟩,Z1514,(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R u7 Z295 7),Z3477,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z4032,Z1001,Z1001⟩,(R u65 Z1679 65),(R u57 Z2502 57)⟩,⟨⟨Z474,Z3665,Z474,Z474⟩,⟨(R u71 Z1156 71),Z4154,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1921 6),Z2787⟩,⟨⟨(R u6 Z638 6),Z3861,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u27 Z1347 27) u59 59),(R u121 Z2100 121),Z2907⟩⟩,⟨⟨⟨Z35,Z3328,Z35,Z35⟩,⟨Z892,Z3972,Z892,Z892⟩,Z1550,Z2360⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3521,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),Z4054,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1748,Z2613⟩,⟨⟨Z528,Z3719,Z528,Z528⟩,Z1202,(R u7 Z1965 7),Z2823⟩,⟨⟨Z686,Z3884,Z686,Z686⟩,Z1415,Z2145,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3380,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z945 u91 91),(R Z3992 u100 100),(R Z945 u91 91),(R Z945 u91 91)⟩,(R u96 Z1619 96),(R u48 Z2386 48)⟩,⟨⟨(R u65 Z402 65),Z3575,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1079,Z4089,Z1079,Z1079⟩,(R Z1796 u100 100),(R u114 Z2674 114)⟩,⟨⟨Z564,Z3767,Z564,Z564⟩,(R u121 Z1261 121),(R u71 Z2002 71),Z2845⟩,⟨⟨(R u71 Z726 71),Z3908,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1454 u61 61),Z2188,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3432,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z978,Z4012,Z978,Z978⟩,(R u96 Z1636 96),Z2422⟩,⟨⟨Z443,Z3632,Z443,Z443⟩,⟨(R u7 Z1120 7),Z4121,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1881,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z602 u5 5),Z3825,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1303,(R (R Z2062 u100 100) u112 112),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z795 1),Z3932,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1487,(R Z2222 u123 123),(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u96 Z3308 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z868 u50 50),(R Z3956 u100 100),(R Z868 u50 50),(R Z868 u50 50)⟩,(R u96 Z1519 96),Z2306⟩,⟨⟨(R u71 Z301 71),Z3489,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1005,Z4038,Z1005,Z1005⟩,Z1693,(R u114 Z2580 114)⟩,⟨⟨(R u27 Z484 27),Z3689,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1170,(R Z4158 u53 53),Z1170,Z1170⟩,(R u70 Z1938 70),(R u114 Z2792 114)⟩,⟨⟨(R u6 Z650 6),Z3868,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1378 27),(R u121 Z2107 121),Z2911⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3337,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z903 27),Z3976,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u96 Z1562 96),Z2365⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3545,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1056 u69 69),Z4060,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1754,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z538,Z3733,Z538,Z538⟩,Z1216,(R u7 Z1973 7),(R Z2832 u53 53)⟩,⟨⟨(R u7 Z695 7),Z3896,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1419 96),Z2154,Z3097⟩⟩,⟨⟨⟨Z162,Z3386,Z162,Z162⟩,⟨Z951,Z3996,Z951,Z951⟩,(R u96 Z1623 96),(R u48 Z2390 48)⟩,⟨⟨(R u65 Z409 65),Z3589,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1093 70),(R Z4107 u100 100),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1806,Z2680⟩,⟨⟨Z571,Z3786,Z571,Z571⟩,Z1281,Z2011,Z2850⟩,⟨⟨(R u71 Z732 71),(R Z3916 u100 100),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1462,(R (R Z2194 u44 44) u59 59),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3437,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z983,Z4016,Z983,Z983⟩,Z1640,(R Z2429 u112 112)⟩,⟨⟨Z453,Z3642,Z453,Z453⟩,⟨(R u7 Z1127 7),(R Z4127 u53 53),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1889,Z2753⟩,⟨⟨Z612,Z3829,Z612,Z612⟩,(R Z1319 u122 122),(R u57 Z2070 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z806 1),Z3936,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1499,Z2265,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z875 114),Z3960,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1525,Z2315⟩,⟨⟨(R u71 Z309 71),Z3508,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1034,Z4044,Z1034,Z1034⟩,(R Z1716 u50 50),(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨Z504,Z3707,Z504,Z504⟩,⟨(R Z1189 u32 32),Z4162,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u70 Z1946 70),(R u114 Z2797 114)⟩,⟨⟨(R u70 Z668 70),Z3876,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u27 Z1385 27),Z2126,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3352,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z911,Z3980,Z911,Z911⟩,(R u96 Z1570 96),(R Z2377 u112 112)⟩,⟨⟨(R u1 Z370 1),Z3563,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1065 6),Z4079,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1769,Z2630⟩,⟨⟨(R Z552 u44 44),Z3750,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u57 Z1226 57),(R u7 Z1978 7),Z2836⟩,⟨⟨(R u7 Z703 7),Z3900,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1428,(R Z2164 u122 122),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3412,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z957,Z4004,Z957,Z957⟩,(R u96 Z1627 96),Z2396⟩,⟨⟨Z421,Z3598,Z421,Z421⟩,⟨(R u70 Z1100 70),(R Z4111 u100 100),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1824 u44 44) u52 52),(R u114 Z2688 114)⟩,⟨⟨Z577,Z3792,Z577,Z577⟩,(R Z1291 u58 58),(R u48 Z2019 48),Z2856⟩,⟨⟨(R u48 Z746 48),Z3920,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1471,Z2201,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3445,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z990,Z4022,Z990,Z990⟩,(R u1 Z1650 1),(R Z2433 u112 112)⟩,⟨⟨Z460,Z3652,Z460,Z460⟩,⟨(R u71 Z1142 71),Z4131,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1900 u69 69),(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z619,Z3835,Z619,Z619⟩,(R u27 Z1328 27),(R u57 Z2078 57),Z2892⟩,⟨⟨(R u65 Z821 65),Z3940,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1504 u32 32),(R (R Z2274 u100 100) u112 112),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3323,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z3968,Z882,Z882⟩,(R u27 Z1545 27),(R Z2325 u125 125)⟩,⟨⟨(R u71 Z313 71),Z3514,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z4049,Z1041,Z1041⟩,(R u114 Z1727 114),Z2594⟩,⟨⟨(R Z524 u91 91),Z3713,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u96 Z1194 96),Z4166,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u70 Z1951 70),Z2812⟩,⟨⟨(R u70 Z676 70),Z3880,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,(R (R Z2141 u44 44) u58 58),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3373,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,Z3984,Z925,Z925⟩,(R u96 Z1614 96),Z2382⟩,⟨⟨(R u1 Z383 1),Z3569,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1073 6),(R Z4085 u53 53),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1786,(R Z2643 u113 113)⟩,⟨⟨Z557,Z3760,Z557,Z557⟩,(R u121 Z1249 121),(R u71 Z1994 71),Z2840⟩,⟨⟨(R u71 Z717 71),Z3904,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1436,(R Z2169 u122 122),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3422,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z974 u52 52),Z4008,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1632 96),Z2408⟩,⟨⟨Z433,Z3610,Z433,Z433⟩,⟨Z1110,Z4117,Z1110,Z1110⟩,(R (R Z1875 u5 5) u53 53),Z2730⟩,⟨⟨Z590,Z3817,Z590,Z590⟩,(R Z1295 u58 58),(R u48 Z2028 48),Z2862⟩,⟨⟨(R u96 Z771 96),Z3928,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1479 u125 125),(R Z2217 u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3471,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z996,Z4028,Z996,Z996⟩,(R u1 Z1659 1),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z469,Z3658,Z469,Z469⟩,⟨(R u71 Z1150 71),Z4137,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1909 6),Z2783⟩,⟨⟨(R Z628 u69 69),Z3854,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1339 27),Z2086,Z2898⟩,⟨⟨(R u65 Z832 65),Z3944,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1510 96),(R (R Z2297 u46 46) u61 61),Z3292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3301,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z847,Z3951,Z847,Z847⟩,Z1516,(R Z2302 u61 61)⟩,⟨⟨(R u7 Z296 7),Z3479,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,Z4034,Z1002,Z1002⟩,(R u65 Z1681 65),(R u57 Z2503 57)⟩,⟨⟨(R u27 Z477 27),Z3666,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1158,Z4155,Z1158,Z1158⟩,(R u6 Z1924 6),Z2788⟩,⟨⟨(R u6 Z641 6),Z3862,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u27 Z1348 27) u59 59),(R u121 Z2102 121),Z2908⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3331,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z3973,Z898,Z898⟩,(R u27 Z1552 27),Z2361⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3522,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),Z4057,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1749,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z529,Z3721,Z529,Z529⟩,(R u96 Z1204 96),(R u7 Z1967 7),Z2824⟩,⟨⟨(R u7 Z688 7),Z3885,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1416,Z2148,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3382,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z948 u91 91),Z3993,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u96 Z1620 96),(R u48 Z2387 48)⟩,⟨⟨(R u65 Z403 65),Z3577,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1086 70),(R Z4102 u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1797 u100 100),(R u114 Z2675 114)⟩,⟨⟨Z566,Z3769,Z566,Z566⟩,(R Z1263 u91 91),(R u71 Z2003 71),Z2846⟩,⟨⟨(R u71 Z727 71),Z3911,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1455,(R (R Z2191 u44 44) u59 59),Z3198⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3433,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z979,Z4013,Z979,Z979⟩,(R u96 Z1637 96),Z2424⟩,⟨⟨Z448,Z3633,Z448,Z448⟩,⟨(R u7 Z1122 7),Z4122,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1883,(R Z2750 u125 125)⟩,⟨⟨Z607,Z3826,Z607,Z607⟩,Z1312,(R (R Z2063 u100 100) u112 112),(R Z2882 u52 52)⟩,⟨⟨(R u1 Z798 1),Z3933,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1488,Z2252,Z3245⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3311 u112 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z870 u50 50),Z3957,(R Z870 u50 50),(R Z870 u50 50)⟩,(R u96 Z1520 96),Z2309⟩,⟨⟨(R u71 Z302 71),Z3491,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1009,Z4039,Z1009,Z1009⟩,Z1695,(R u114 Z2583 114)⟩,⟨⟨(R u27 Z490 27),Z3697,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1176,(R Z4159 u53 53),Z1176,Z1176⟩,(R u70 Z1940 70),Z2793⟩,⟨⟨(R u70 Z661 70),Z3873,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1379 27),(R u121 Z2109 121),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3339,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z3977,Z905,Z905⟩,(R u96 Z1563 96),Z2372⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3546,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z4061,Z1057,Z1057⟩,Z1760,(R Z2620 u59 59)⟩,⟨⟨Z544,Z3735,Z544,Z544⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1974 7),Z2833⟩,⟨⟨(R u7 Z697 7),Z3897,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1420 96),Z2156,Z3098⟩⟩,⟨⟨⟨Z163,Z3388,Z163,Z163⟩,⟨Z952,Z3997,Z952,Z952⟩,(R u96 Z1624 96),(R u48 Z2392 48)⟩,⟨⟨(R u65 Z411 65),Z3591,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1095 70),(R (R Z4108 u53 53) u100 100),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1820 u44 44) u52 52),Z2682⟩,⟨⟨Z574,Z3787,Z574,Z574⟩,Z1283,(R u48 Z2013 48),Z2853⟩,⟨⟨Z735,Z3917,Z735,Z735⟩,Z1465,(R (R Z2195 u44 44) u59 59),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3439,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z984,Z4018,Z984,Z984⟩,(R u1 Z1644 1),(R Z2430 u112 112)⟩,⟨⟨Z454,Z3644,Z454,Z454⟩,⟨(R u7 Z1129 7),Z4128,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1890,Z2767⟩,⟨⟨Z613,Z3830,Z613,Z613⟩,(R Z1320 u122 122),(R u57 Z2072 57),Z2886⟩,⟨⟨(R u1 Z808 1),Z3937,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1500,(R (R Z2270 u100 100) u112 112),(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z3961,Z876,Z876⟩,Z1526,Z2317⟩,⟨⟨(R u71 Z310 71),Z3509,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,Z4045,Z1035,Z1035⟩,(R Z1718 u50 50),(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨Z507,Z3708,Z507,Z507⟩,⟨Z1190,Z4163,Z1190,Z1190⟩,(R u70 Z1947 70),Z2803⟩,⟨⟨(R u70 Z670 70),Z3877,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,(R (R (R Z2138 u44 44) u46 46) u58 58),(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z88,Z3353,Z88,Z88⟩,⟨(R u27 Z913 27),Z3981,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1575,(R Z2378 u112 112)⟩,⟨⟨(R u1 Z373 1),Z3564,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z4080,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1772,Z2639⟩,⟨⟨(R Z553 u44 44),Z3756,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1988 71),Z2837⟩,⟨⟨(R u7 Z704 7),Z3901,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1430,(R Z2166 u122 122),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3413,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z963,(R Z4005 u53 53),Z963,Z963⟩,(R u96 Z1628 96),Z2398⟩,⟨⟨Z424,Z3599,Z424,Z424⟩,⟨(R u70 Z1102 70),(R Z4112 u100 100),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1825 u44 44) u52 52),Z2691⟩,⟨⟨Z578,Z3810,Z578,Z578⟩,(R Z1292 u58 58),(R u48 Z2022 48),Z2857⟩,⟨⟨(R u48 Z752 48),Z3921,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1476 u125 125),Z2203,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3446,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z992,Z4023,Z992,Z992⟩,(R u1 Z1653 1),(R u48 Z2444 48)⟩,⟨⟨Z463,Z3653,Z463,Z463⟩,⟨(R u71 Z1144 71),Z4134,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1901 u69 69),(R u114 Z2780 114)⟩,⟨⟨Z622,Z3837,Z622,Z622⟩,(R u27 Z1330 27),(R u57 Z2080 57),Z2893⟩,⟨⟨(R u65 Z824 65),Z3941,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1505 u32 32),(R (R Z2275 u100 100) u112 112),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3324,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z884 114),(R Z3969 u53 53),(R u114 Z884 114),(R u114 Z884 114)⟩,(R u27 Z1546 27),(R Z2326 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3515,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1043,(R Z4051 u100 100),Z1043,Z1043⟩,(R u114 Z1736 114),Z2606⟩,⟨⟨(R Z525 u91 91),Z3715,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1196,Z4167,Z1196,Z1196⟩,Z1952,Z2813⟩,⟨⟨(R u70 Z677 70),Z3881,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1412 96),(R (R Z2142 u46 46) u58 58),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3375,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z3987,Z928,Z928⟩,(R u96 Z1616 96),(R u48 Z2383 48)⟩,⟨⟨Z391,Z3570,Z391,Z391⟩,⟨(R u6 Z1074 6),Z4086,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1789,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z560,Z3761,Z560,Z560⟩,(R u121 Z1251 121),(R u71 Z1997 71),Z2841⟩,⟨⟨(R u71 Z720 71),Z3905,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1450 u61 61),Z2170,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3424,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z975 u52 52),Z4009,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1633 96),Z2419⟩,⟨⟨Z434,Z3611,Z434,Z434⟩,⟨(R u7 Z1113 7),(R Z4118 u53 53),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z1878 u5 5) u53 53),Z2736⟩,⟨⟨Z596,Z3821,Z596,Z596⟩,Z1297,Z2034,Z2863⟩,⟨⟨(R u96 Z777 96),(R Z3929 u53 53),(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1480 u125 125),(R Z2219 u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3472,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,Z4029,Z998,Z998⟩,(R u65 Z1670 65),(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨Z471,Z3660,Z471,Z471⟩,⟨(R u71 Z1152 71),Z4138,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1912 6),(R u114 Z2784 114)⟩,⟨⟨(R Z632 u69 69),Z3858,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R u27 Z1344 27) u59 59),(R u121 Z2093 121),Z2902⟩,⟨⟨(R u65 Z835 65),Z3945,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1511 96),(R Z2298 u46 46),(R u96 Z3294 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
