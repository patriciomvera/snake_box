import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2458539 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 17114718383) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 3408249) (lf 99517413499043) (lf 99517413499043)) (lf 4362592317) (lf 51133398278171)) (node (node (lf 401425) (lf 141304224653533) (lf 401425) (lf 401425)) (node (lf 90673421238059478307651620) (lf 12482723847) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15503777987) (lf 69825498701911)) (node (node (lf 1677910037) (lf 3244301) (lf 1677910037) (lf 1677910037)) (node (lf 33538661834773) (lf 102265856147496) (lf 33538661834773) (lf 33538661834773)) (lf 5436465227) (lf 6778806339)) (node (node (lf 4228112407) (lf 3195211) (lf 4228112407) (lf 4228112407)) (node (lf 855786745484361882) (lf 136354475212896) (lf 855786745484361882) (lf 855786745484361882)) (lf 119311307415701) (lf 66527500738601))) (node (node (node (lf 303109) (lf 15906513073) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 3408255) (lf 56628003282983) (lf 56628003282983)) (lf 1153027620231151776) (lf 990912328639266970)) (node (node (lf 10403094675) (lf 141304358953151) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 16643981319) (lf 7449468971) (lf 7449468971)) (lf 15638077637) (lf 123710025162959)) (node (node (lf 32437673631771) (lf 3162395) (lf 32437673631771) (lf 32437673631771)) (node (lf 516119) (lf 123157382692916) (lf 516119) (lf 516119)) (lf 16040714443) (lf 55531981545509)) (node (node (lf 53328528793625) (lf 3408215) (lf 53328528793625) (lf 53328528793625)) (lf 95507501207548606221221916) (lf 12617996333166656897046) (lf 16712016101))) (node (node (node (lf 237585) (lf 2023635) (lf 237585) (lf 237585)) (node (lf 92919941079177) (lf 12080685108) (lf 92919941079177) (lf 92919941079177)) (lf 15235326147) (lf 68725987057693)) (node (node (lf 83418980732527781374738436) (lf 141304358969569) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416605737) (lf 14227767313) (lf 35737416605737) (lf 35737416605737)) (lf 12175256455500821782594) (lf 9371954918370892693662)) (node (node (lf 837756402579759250) (lf 3195179) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120705077) (lf 116561118134336) (lf 8120705077) (lf 8120705077)) (lf 1728595) (lf 1062977070778040484)) (node (node (lf 8265006124671624741008) (lf 3490145) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139100905971869) (lf 66526426882133) (lf 1630363545496207402))) (node (node (node (lf 385041) (lf 141303956300009) (lf 385041) (lf 385041)) (node (lf 10994520702001000833058) (lf 15436128358) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 117111747289283) (lf 139103322218701)) (node (node (lf 2080579607) (lf 3162371) (lf 2080579607) (lf 2080579607)) (node (lf 3557187603) (lf 17046683665) (lf 3557187603) (lf 3557187603)) (lf 7315529805) (lf 141302345490641)) (node (node (lf 14832345243) (lf 3440955) (lf 14832345243) (lf 14832345243)) (node (lf 11584834534455804051482) (lf 139652204838996) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14430134467) (lf 135805324288167)) (node (node (lf 12013887651) (lf 3391851) (lf 12013887651) (lf 12013887651)) (lf 8523341871) (lf 123709622509721) (lf 16980484269)))) (node (node (node (node (lf 1204357) (lf 16040960233) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 3506553) (lf 125905692598437) (lf 125905692598437)) (lf 11806208975238779502624) (lf 12765570287955625000986)) (node (node (lf 1450129) (lf 140754468831420) (lf 1450129) (lf 1450129)) (node (lf 12684992683) (lf 14227767303) (lf 12684992683) (lf 12684992683)) (lf 127007486173379) (lf 52232909938767)) (node (node (lf 119307280507029) (lf 3162383) (lf 119307280507029) (lf 119307280507029)) (node (lf 103915996995749) (lf 119858042454056) (lf 103915996995749) (lf 103915996995749)) (lf 5302214727) (lf 6913024035)) (node (node (lf 10805829783) (lf 3211601) (lf 10805829783) (lf 10805829783)) (node (lf 35738222026781) (lf 136354743648356) (lf 35738222026781) (lf 35738222026781)) (lf 990910679573217428) (lf 136904835916005))) (node (node (node (lf 1351813) (lf 17248690353) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 3539327) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1597507) (lf 53332555817037)) (node (node (lf 12013723795) (lf 140204310257855) (lf 12013723795) (lf 12013723795)) (node (lf 11879702695) (lf 17046683655) (lf 11879702695) (lf 11879702695)) (lf 15638143185) (lf 140202833862815)) (node (node (lf 50031738740763) (lf 3522847) (lf 50031738740763) (lf 50031738740763)) (node (lf 532533) (lf 138550545711156) (lf 532533) (lf 532533)) (lf 8781650092566125297862) (lf 13134568226422340206660)) (node (node (lf 53330676293657) (lf 3227993) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472891) (lf 122610110881991) (lf 16712016041))) (node (node (node (lf 9887797121271134814212) (lf 1728691) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1044931881915957412) (lf 12885991488) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 14161633475) (lf 123709890978005)) (node (node (lf 99516339626131) (lf 141304358772929) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783081) (lf 14630469649) (lf 106114751783081) (lf 106114751783081)) (lf 120410416439491) (lf 106389051217826615441096736)) (node (node (lf 2214830107) (lf 3522861) (lf 2214830107) (lf 2214830107)) (node (lf 4362412057) (lf 125357211287616) (lf 4362412057) (lf 4362412057)) (lf 5704933395) (lf 1892455)) (node (node (lf 6644080675) (lf 3424613) (lf 6644080675) (lf 6644080675)) (lf 9298023808193998979228) (lf 66526426882073) (lf 8389501029))) (node (node (node (lf 1302673) (lf 140754200477928) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 16912523388) (lf 102816082649251) (lf 102816082649251)) (lf 15369609413) (lf 9298167940976811344076)) (node (node (lf 5838725143) (lf 3227907) (lf 5838725143) (lf 5838725143)) (node (lf 3959840803) (lf 102264782405656) (lf 3959840803) (lf 3959840803)) (lf 14027432139) (lf 123709890896033)) (node (node (lf 12684861589) (lf 3277117) (lf 12684861589) (lf 12684861589)) (node (lf 105016045559987) (lf 126458199326806) (lf 105016045559987) (lf 105016045559987)) (lf 1744981) (lf 131407143297191)) (node (node (lf 29139809902627) (lf 3178861) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117051) (lf 15101272277) (lf 1957999)))) (node (node (node (node (lf 1335431) (lf 17248936169) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 3391869) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197744817) (lf 122610379350227)) (node (node (lf 1812111379) (lf 2089087) (lf 1812111379) (lf 1812111379)) (node (lf 15906250925) (lf 14630469639) (lf 15906250925) (lf 15906250925)) (lf 14027382981) (lf 69825364451359)) (node (node (lf 119307817394325) (lf 3326223) (lf 119307817394325) (lf 119307817394325)) (node (lf 103366241173668) (lf 136350717116456) (lf 103366241173668) (lf 103366241173668)) (lf 7449731143) (lf 15369789635)) (node (node (lf 12819095707) (lf 3162451) (lf 12819095707) (lf 12819095707)) (node (lf 68723570860085) (lf 138553901154406) (lf 68723570860085) (lf 68723570860085)) (lf 1761367) (lf 1908967))) (node (node (node (lf 319495) (lf 1153052362329948336) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 1187845) (lf 127005338427555) (lf 127005338427555)) (lf 5033746499) (lf 68725718605909)) (node (node (lf 7748434236364146507923) (lf 1153061708849987774) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226795) (lf 11274616849) (lf 12819226795) (lf 12819226795)) (lf 1044953874094915720) (lf 140202699612367)) (node (node (lf 120407194837147) (lf 3457315) (lf 120407194837147) (lf 120407194837147)) (node (lf 532521) (lf 117660227125306) (lf 532521) (lf 532521)) (lf 14027448525) (lf 13134568226422339960868)) (node (node (lf 123708011454623) (lf 3490139) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021037) (lf 9076798002144061571270) (lf 7449976907))) (node (node (node (lf 1286277) (lf 16712130775) (lf 1286277) (lf 1286277)) (node (lf 1044931881915941000) (lf 14362386518) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 46734412128323) (lf 121510733455565)) (node (node (lf 117108525703317) (lf 17249050849) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686313) (lf 15301640209) (lf 11879686313) (lf 11879686313)) (lf 119860593516738) (lf 12986944727638820388896)) (node (node (lf 2214830101) (lf 3375413) (lf 2214830101) (lf 2214830101)) (node (lf 11511308769137906745368) (lf 139650862661696) (lf 11511308769137906745368) (lf 11511308769137906745368)) (lf 6107586627) (lf 61029808365639)) (node (node (lf 87650737709102135901454371) (lf 3408231) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738356244511) (lf 66526963769369) (lf 8389500973))) (node (node (node (lf 1433735) (lf 140754200363224) (lf 1433735) (lf 1433735)) (node (lf 102266259726498) (lf 1105937) (lf 102266259726498) (lf 102266259726498)) (lf 1630279) (lf 9298154428528259072156)) (node (node (lf 118208171548823) (lf 3416479) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170899) (lf 119856968712216) (lf 12148170899) (lf 12148170899)) (lf 14027432133) (lf 8302034753247350751392)) (node (node (lf 1302559) (lf 3178821) (lf 1302559) (lf 1302559)) (node (lf 103916399583387) (lf 123159932829786) (lf 103916399583387) (lf 103916399583387)) (lf 12544200349672429731908) (lf 8781695141208057757862)) (node (node (lf 29140078370853) (lf 3359091) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866527) (lf 14564368537) (lf 8523735119)))) (node (node (node (node (lf 1597603) (lf 16040730801) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 3506557) (lf 1368103) (lf 1368103)) (lf 141300197728417) (lf 122610245066907)) (node (node (lf 3422740499) (lf 1720444884026638398) (lf 3422740499) (lf 3422740499)) (node (lf 8707709976289488486564) (lf 15301640199) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14564335815) (lf 123710025195735)) (node (node (lf 972861642219094152) (lf 3277077) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 103366241058964) (lf 105565196386356) (lf 103366241058964) (lf 103366241058964)) (lf 14966989007) (lf 1035953273856082082)) (node (node (lf 14966841503) (lf 3424597) (lf 14966841503) (lf 14966841503)) (node (lf 68723839311917) (lf 139654889193596) (lf 68723839311917) (lf 68723839311917)) (lf 48934106488855) (lf 15638257833))) (node (node (node (lf 1368199) (lf 811059) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 10201636888) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6644392003) (lf 53332555767885)) (node (node (lf 46731190542357) (lf 17249067261) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040583343) (lf 12482723857) (lf 16040583343) (lf 16040583343)) (lf 6107537483) (lf 9371954918371161194702)) (node (node (lf 102815008776339) (lf 3227941) (lf 102815008776339) (lf 102815008776339)) (node (lf 991273) (lf 126456320278586) (lf 991273) (lf 991273)) (lf 15101206733) (lf 125909316706469)) (node (node (lf 123708011454617) (lf 3342687) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472885) (lf 9076798002144061472918) (lf 7315480619))) (node (node (node (lf 1679517) (lf 1144050661371723990) (lf 1679517) (lf 1679517)) (node (lf 3959791659) (lf 15033475168) (lf 3959791659) (lf 3959791659)) (lf 11953940561512599404548) (lf 139103053766813)) (node (node (lf 7822122132367603810436) (lf 17249018049) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466419) (lf 16643981329) (lf 1466419) (lf 1466419)) (lf 6241755211) (lf 123710025212065)) (node (node (lf 6241624093) (lf 3424567) (lf 6241624093) (lf 6241624093)) (node (lf 34638576115755) (lf 125358553464916) (lf 34638576115755) (lf 34638576115755)) (lf 14698586323) (lf 13208337187768711561254)) (node (node (lf 15235063971) (lf 3178857) (lf 15235063971) (lf 15235063971)) (lf 69823350956063) (lf 136903762043093) (lf 16980484325))) (node (node (node (lf 1695919) (lf 208915598770236) (lf 1695919) (lf 1695919)) (node (lf 7315234859) (lf 11274616839) (lf 7315234859) (lf 7315234859)) (lf 12027664488512300269574) (lf 53332690034767)) (node (node (lf 963857191877664902) (lf 3547567) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1482805) (lf 136349643374616) (lf 1482805) (lf 1482805)) (lf 15906480325) (lf 9445746396616225063072)) (node (node (lf 6375612447) (lf 3162439) (lf 6375612447) (lf 6375612447)) (node (lf 855787295844221098) (lf 138553095848026) (lf 855787295844221098) (lf 855787295844221098)) (lf 12544200349672429617172) (lf 1908841)) (node (node (lf 88253503491431971867082756) (lf 3506547) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9371810785588751483038) (lf 136904298930329) (lf 17114718439))))) (node (node (node (node (node (lf 548883) (lf 140203773452495) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 3424633) (lf 125905692565667) (lf 125905692565667)) (lf 35738356260897) (lf 51133398212635)) (node (node (lf 663569) (lf 141304224522429) (lf 663569) (lf 663569)) (node (lf 97318390292645) (lf 12483354682) (lf 97318390292645) (lf 97318390292645)) (lf 14430101703) (lf 53332690001951)) (node (node (lf 2214797335) (lf 3260685) (lf 2214797335) (lf 2214797335)) (node (lf 4094074917) (lf 105564391079976) (lf 4094074917) (lf 4094074917)) (lf 5436465223) (lf 6778806307)) (node (node (lf 6375858207) (lf 3244363) (lf 6375858207) (lf 6375858207)) (node (lf 1548349) (lf 138553498501216) (lf 1548349) (lf 1548349)) (lf 121510330671253) (lf 1621361843598311464))) (node (node (node (lf 565253) (lf 17248886993) (lf 565253) (lf 565253)) (node (lf 6912548903) (lf 3441023) (lf 6912548903) (lf 6912548903)) (lf 9445602264933595480224) (lf 999919527894007962)) (node (node (lf 12013707411) (lf 141304358887647) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 16644104312) (lf 4228243495) (lf 4228243495)) (lf 14027366537) (lf 140202833862871)) (node (node (lf 50029859676187) (lf 3195163) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228276263) (lf 125356405981236) (lf 4228276263) (lf 4228276263)) (lf 14966972615) (lf 59930430971973)) (node (node (lf 53330676293663) (lf 3424599) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187765) (lf 12617969311018801217558) (lf 136904835899561))) (node (node (node (lf 368657) (lf 2023603) (lf 368657) (lf 368657)) (node (lf 128104447402149) (lf 12482723845) (lf 128104447402149) (lf 128104447402149)) (lf 13624729795) (lf 68725718556749)) (node (node (lf 86321931657363) (lf 141304358969537) (lf 86321931657363) (lf 86321931657363)) (node (lf 11215841098488869093392) (lf 14228267092) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 113813212455107) (lf 9371950412022486253726)) (node (node (lf 981871590655615122) (lf 3244331) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3557105689) (lf 117660629778496) (lf 3557105689) (lf 3557105689)) (lf 5839167571) (lf 1044961022799544484)) (node (node (lf 8265006124671490523280) (lf 3514795) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 7084401006900703232156) (lf 48934106603545) (lf 1630362445313294378))) (node (node (node (lf 647185) (lf 141303956299993) (lf 647185) (lf 647185)) (node (lf 96218878664867) (lf 16643981317) (lf 96218878664867) (lf 96218878664867)) (lf 125907840311491) (lf 139103322218653)) (node (node (lf 47830836387863) (lf 3187075) (lf 47830836387863) (lf 47830836387863)) (node (lf 483379) (lf 17046839422) (lf 483379) (lf 483379)) (lf 6241755205) (lf 141302345490593)) (node (node (lf 10805813397) (lf 3473723) (lf 10805813397) (lf 10805813397)) (node (lf 11584834534455803985946) (lf 119861129461846) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14430134419) (lf 131407143526599)) (node (node (lf 15235113123) (lf 3441003) (lf 15235113123) (lf 15235113123)) (lf 8523341855) (lf 16711885015) (lf 139104127590605)))) (node (node (node (node (lf 1335429) (lf 17248936173) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 3187075) (lf 125906229469349) (lf 125906229469349)) (lf 106115691421857) (lf 12765570287955624935450)) (node (node (lf 1712273) (lf 140754468700348) (lf 1712273) (lf 1712273)) (node (lf 15906218155) (lf 14228185172) (lf 15906218155) (lf 15906218155)) (lf 127008023044291) (lf 69825364451415)) (node (node (lf 119307817394327) (lf 3211535) (lf 119307817394327) (lf 119307817394327)) (node (lf 103915996995733) (lf 123156577386536) (lf 103915996995733) (lf 103915996995733)) (lf 6375989323) (lf 811075)) (node (node (lf 12819112095) (lf 3244369) (lf 12819112095) (lf 12819112095)) (node (lf 68723839311931) (lf 138553766936676) (lf 68723839311931) (lf 68723839311931)) (lf 972894631594852500) (lf 15638257893))) (node (node (node (lf 1613957) (lf 1153052362330144976) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 1105925) (lf 96218610196643) (lf 96218610196643)) (lf 4765294659) (lf 68725987057755)) (node (node (lf 14161207443) (lf 140203773386943) (lf 14161207443) (lf 14161207443)) (node (lf 12819243183) (lf 17046757502) (lf 12819243183) (lf 12819243183)) (lf 1044953874766020804) (lf 122610245099727)) (node (node (lf 50031738707987) (lf 3178785) (lf 50031738707987) (lf 50031738707987)) (node (lf 434217) (lf 139650057355316) (lf 434217) (lf 434217)) (lf 1712209) (lf 13134568226422340206628)) (node (node (lf 87045020344130017658339344) (lf 3359067) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 103916399665325) (lf 135804250415255) (lf 1908905))) (node (node (node (lf 1286289) (lf 135255098540210) (lf 1286289) (lf 1286289)) (node (lf 8560081976655523119240) (lf 14227767301) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15235375299) (lf 123709890977997)) (node (node (lf 117108525670547) (lf 17249050873) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702697) (lf 14630920282) (lf 11879702697) (lf 11879702697)) (lf 113263389532354) (lf 12986944728738600517664)) (node (node (lf 1946378261) (lf 3178801) (lf 1946378261) (lf 1946378261)) (node (lf 8120705065) (lf 126456722931776) (lf 8120705065) (lf 8120705065)) (lf 6107619411) (lf 57731273482311)) (node (node (lf 2886000675) (lf 3457381) (lf 2886000675) (lf 2886000675)) (lf 1564735) (lf 66526963769429) (lf 7315693645))) (node (node (node (lf 1433745) (lf 140754200477912) (lf 1433745) (lf 1433745)) (node (lf 95669055742114) (lf 17046683653) (lf 95669055742114) (lf 95669055742114)) (lf 15369674949) (lf 8265136760400524181660)) (node (node (lf 84023517438318590189256710) (lf 3260675) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959840787) (lf 105563317338136) (lf 3959840787) (lf 3959840787)) (lf 13758980293) (lf 141302345474209)) (node (node (lf 14832345237) (lf 3350935) (lf 14832345237) (lf 14832345237)) (node (lf 105016045559979) (lf 136353804124246) (lf 105016045559979) (lf 105016045559979)) (lf 48933972369477) (lf 135805189808295)) (node (node (lf 55528088969251) (lf 3342701) (lf 55528088969251) (lf 55528088969251)) (lf 140200686117039) (lf 136904298930389) (lf 8523735143)))) (node (node (node (node (lf 1597575) (lf 16040927409) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 3416479) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 141300197744801) (lf 122610379350219)) (node (node (lf 3422724115) (lf 210015244632158) (lf 3422724115) (lf 3422724115)) (node (lf 12684992677) (lf 14630838362) (lf 12684992677) (lf 12684992677)) (lf 14564253893) (lf 69825364418639)) (node (node (lf 720660063086346376) (lf 3178773) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103366241173652) (lf 138549740404776) (lf 103366241173652) (lf 103366241173652)) (lf 7449862223) (lf 15369789603)) (node (node (lf 14966579355) (lf 3277139) (lf 14966579355) (lf 14966579355)) (node (lf 68723570860077) (lf 139653412798566) (lf 68723570860077) (lf 68723570860077)) (lf 48934106587207) (lf 15638257833))) (node (node (node (lf 581639) (lf 1153052362061512880) (lf 581639) (lf 581639)) (node (lf 783718705347707014) (lf 1089553) (lf 783718705347707014) (lf 783718705347707014)) (lf 5570617411) (lf 51133398294557)) (node (node (lf 1220629) (lf 1153061708313116862) (lf 1220629) (lf 1220629)) (node (lf 16040452267) (lf 11275477032) (lf 16040452267) (lf 16040452267)) (lf 1044953874766020744) (lf 140202699612319)) (node (node (lf 102814874558611) (lf 3522851) (lf 102814874558611) (lf 102814874558611)) (node (lf 532505) (lf 119859250413626) (lf 532505) (lf 532505)) (lf 15101206735) (lf 128108474425541)) (node (node (lf 106113677893785) (lf 3277149) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021021) (lf 8191327264458147414166) (lf 7449976875))) (node (node (node (lf 1417349) (lf 17114783975) (lf 1417349) (lf 1417349)) (node (lf 1400875) (lf 14630469637) (lf 1400875) (lf 1400875)) (lf 55531042021443) (lf 139103053766869)) (node (node (lf 117110136316053) (lf 17249050817) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953460909) (lf 15302008932) (lf 12953460909) (lf 12953460909)) (lf 1679437) (lf 123710025212121)) (node (node (lf 4093911069) (lf 3391797) (lf 4093911069) (lf 4093911069)) (node (lf 1531963) (lf 117661971955796) (lf 1531963) (lf 1531963)) (lf 6107586579) (lf 56631493189671)) (node (node (lf 11208532131) (lf 3424615) (lf 11208532131) (lf 11208532131)) (lf 69823350956091) (lf 12691900403601495457816) (lf 68726792429645))) (node (node (node (lf 1695879) (lf 2072701) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 1187975) (lf 1417261) (lf 1417261)) (lf 47834057990211) (lf 9298167940976408625308)) (node (node (lf 118208171532435) (lf 3449251) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824099) (lf 123155503644696) (lf 12550824099) (lf 12550824099)) (lf 14832771277) (lf 9445746397716005191840)) (node (node (lf 2214846491) (lf 3195205) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276699) (lf 125358956118106) (lf 105015911276699) (lf 105015911276699)) (lf 12544200349672429731860) (lf 9076843046387410583718)) (node (node (lf 55528357437477) (lf 3391859) (lf 55528357437477) (lf 55528357437477)) (lf 864796144299262110) (lf 136903762026649) (lf 8523735087)))) (node (node (node (node (lf 873787397950718084) (lf 17248919785) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2751782947) (lf 3539325) (lf 2751782947) (lf 2751782947)) (lf 141300197630113) (lf 999920078253867210)) (node (node (lf 3422773267) (lf 1720444884026638398) (lf 3422773267) (lf 3422773267)) (node (lf 1433647) (lf 15301927012) (lf 1433647) (lf 1433647)) (lf 14027382921) (lf 123710025195727)) (node (node (lf 972865490711134344) (lf 3326229) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 516147) (lf 116560312827956) (lf 516147) (lf 516147)) (lf 16040730831) (lf 1876069)) (node (node (lf 8191210140627843104918) (lf 3473749) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311901) (lf 52232641470535) (lf 16712016101))) (node (node (node (lf 1630343) (lf 679987) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 11274616837) (lf 1384489) (lf 1384489)) (lf 13356277955) (lf 68725987057749)) (node (node (lf 46732801155093) (lf 141304359002337) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 12483436602) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5302214723) (lf 8265145767599913156766)) (node (node (lf 120407194820755) (lf 3309861) (lf 120407194820755) (lf 120407194820755)) (node (lf 991257) (lf 136351925076026) (lf 991257) (lf 991257)) (lf 1712333) (lf 128108474179749)) (node (node (lf 7084274890716363292816) (lf 3375457) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472877) (lf 9076798001593970114710) (lf 7449894987))) (node (node (node (lf 1679533) (lf 2039929) (lf 1679533) (lf 1679533)) (node (lf 3154468899) (lf 15301640197) (lf 3154468899) (lf 3154468899)) (lf 13758931139) (lf 123709890928845)) (node (node (lf 7822230220957683957892) (lf 141303956119745) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 434227) (lf 16644186232) (lf 434227) (lf 434227)) (lf 7315497035) (lf 123710025179345)) (node (node (lf 10805813403) (lf 3309881) (lf 10805813403) (lf 10805813403)) (node (lf 34638576115739) (lf 126458065109076) (lf 34638576115739) (lf 34638576115739)) (lf 14295916739) (lf 13208364209366475784230)) (node (node (lf 11476983971) (lf 3211625) (lf 11476983971) (lf 11476983971)) (lf 8523341883) (lf 119311441764505) (lf 15906676941))) (node (node (node (lf 927837191354318982) (lf 208915598639164) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009381) (lf 11275395112) (lf 4094009381) (lf 4094009381)) (lf 12027736546106338197510) (lf 69825498701915)) (node (node (lf 963857191810515078) (lf 3383707) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094074931) (lf 138548666662936) (lf 4094074931) (lf 4094074931)) (lf 15906611405) (lf 1859683)) (node (node (lf 2080595991) (lf 3211591) (lf 2080595991) (lf 2080595991)) (node (lf 855787295844221082) (lf 139652607492186) (lf 855787295844221082) (lf 855787295844221082)) (lf 121510330785941) (lf 66527500755045)) (node (node (lf 88255274378863047984037892) (lf 3539315) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1144019871287591070) (lf 16711884953) (lf 16040911055))))) (node (node (node (node (node (lf 548899) (lf 140203773452463) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 3449251) (lf 125906229436579) (lf 125906229436579)) (lf 4362592289) (lf 50033349713947)) (node (node (lf 1187977) (lf 139104127525053) (lf 1187977) (lf 1187977)) (node (lf 11879686315) (lf 12885426183) (lf 11879686315) (lf 11879686315)) (lf 15503843527) (lf 69825498701903)) (node (node (lf 2214797333) (lf 3293453) (lf 2214797333) (lf 2214797333)) (node (lf 4094074901) (lf 116559507521576) (lf 4094074901) (lf 4094074901)) (lf 6376005711) (lf 843875)) (node (node (lf 86441664369572614550798358) (lf 3342667) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738222026805) (lf 139653010145376) (lf 35738222026805) (lf 35738222026805)) (lf 990910679573217476) (lf 1621361843598295080))) (node (node (node (lf 1122437) (lf 17248886961) (lf 1122437) (lf 1122437)) (node (lf 6912532515) (lf 3473791) (lf 6912532515) (lf 6912532515)) (lf 1153027620231053472) (lf 1810525)) (node (node (lf 14161191059) (lf 141304358756543) (lf 14161191059) (lf 14161191059)) (node (lf 7449600047) (lf 16912449543) (lf 7449600047) (lf 7449600047)) (lf 15638143173) (lf 123710025162911)) (node (node (lf 32437539397651) (lf 3244315) (lf 32437539397651) (lf 32437539397651)) (node (lf 4228276247) (lf 126455917625396) (lf 4228276247) (lf 4228276247)) (lf 16040714439) (lf 59930430971941)) (node (node (lf 53328528777241) (lf 3473751) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187757) (lf 12617996333166656798742) (lf 15638241449))) (node (node (node (lf 630801) (lf 1859795) (lf 630801) (lf 630801)) (node (lf 97318121808009) (lf 12483338298) (lf 97318121808009) (lf 97318121808009)) (lf 14161600707) (lf 68725718556701)) (node (node (lf 99516071190675) (lf 17249067233) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783085) (lf 14362001425) (lf 106114751783085) (lf 106114751783085)) (lf 120410416455883) (lf 1843297)) (node (node (lf 981886983952629915) (lf 3309867) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120606761) (lf 119859653066816) (lf 8120606761) (lf 8120606761)) (lf 6107603027) (lf 1062975421309026468)) (node (node (lf 1335331) (lf 3375461) (lf 1335331) (lf 1335331)) (lf 9298023808194401632412) (lf 66526963769431) (lf 1630363544824922154))) (node (node (node (lf 647215) (lf 141303956185305) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 16644087928) (lf 102816082665643) (lf 102816082665643)) (lf 125908377182403) (lf 139103053717709)) (node (node (lf 5838675991) (lf 3195139) (lf 5838675991) (lf 5838675991)) (node (lf 417827) (lf 92369177608216) (lf 417827) (lf 417827)) (lf 7315497029) (lf 123709890961617)) (node (node (lf 12684894365) (lf 3506491) (lf 12684894365) (lf 12684894365)) (node (lf 11584825526706189451290) (lf 123159664394326) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14698569923) (lf 131407143526567)) (node (node (lf 8338730055520019054755) (lf 3457387) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691405487) (lf 14564384921) (lf 139104127590573)))) (node (node (node (node (lf 1597573) (lf 16040960209) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 3219847) (lf 125906229502117) (lf 125906229502117)) (lf 141300197744829) (lf 12765561280206010400794)) (node (node (lf 1204243) (lf 139104060407996) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 14362001415) (lf 11879686309) (lf 11879686309)) (lf 127008023109831) (lf 52232909938719)) (node (node (lf 119307280507017) (lf 3244303) (lf 119307280507017) (lf 119307280507017)) (node (lf 103915996881045) (lf 125355600674856) (lf 103915996881045) (lf 103915996881045)) (lf 7449731147) (lf 811043)) (node (node (lf 14966595743) (lf 3260753) (lf 14966595743) (lf 14966595743)) (node (lf 33539064504365) (lf 139653278580836) (lf 33539064504365) (lf 33539064504365)) (lf 990909030104334484) (lf 128108608659625))) (node (node (node (lf 1105927) (lf 1153052362330144944) (lf 1105927) (lf 1105927)) (node (lf 127004935774371) (lf 1089543) (lf 127004935774371) (lf 127004935774371)) (lf 5033730115) (lf 53332555816989)) (node (node (lf 12013756563) (lf 1153061708850118878) (lf 12013756563) (lf 12013756563)) (node (lf 16040468655) (lf 10200743953) (lf 16040468655) (lf 16040468655)) (lf 972891882010476680) (lf 140202699612375)) (node (node (lf 10404224882845128286226) (lf 3277089) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 434201) (lf 105565599039546) (lf 434201) (lf 434201)) (lf 1513254010252525584) (lf 13134550210374361710628)) (node (node (lf 106113677910169) (lf 3391835) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665309) (lf 118211661586583) (lf 16712016041))) (node (node (node (lf 1417361) (lf 17114800375) (lf 1417361) (lf 1417361)) (node (lf 1044928033423917192) (lf 14228168788) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 8338874188302428700867) (lf 139103322218715)) (node (node (lf 117110136283283) (lf 141304224751841) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460911) (lf 15033171985) (lf 12953460911) (lf 12953460911)) (lf 119860593524939) (lf 12986944728738600452128)) (node (node (lf 4093878299) (lf 3211569) (lf 4093878299) (lf 4093878299)) (node (lf 8120705049) (lf 136352327729216) (lf 8120705049) (lf 8120705049)) (lf 5839151171) (lf 61029942616135)) (node (node (lf 3422904355) (lf 3506533) (lf 3422904355) (lf 3422904355)) (lf 4362592315) (lf 53332287332377) (lf 7315693613))) (node (node (node (lf 1695889) (lf 136905708339416) (lf 1695889) (lf 1695889)) (node (lf 102266259734699) (lf 17046741118) (lf 102266259734699) (lf 102266259734699)) (lf 125908377247941) (lf 9298167940976811344028)) (node (node (lf 87421443301523) (lf 3326211) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550840499) (lf 116558433779736) (lf 12550840499) (lf 12550840499)) (lf 14832738507) (lf 141302345375905)) (node (node (lf 14832607389) (lf 3522881) (lf 14832607389) (lf 14832607389)) (node (lf 105016045559963) (lf 138552827412566) (lf 105016045559963) (lf 105016045559963)) (lf 51132995625029) (lf 9076870068535266394310)) (node (node (lf 55528357404707) (lf 3285391) (lf 55528357404707) (lf 55528357404707)) (lf 140200686117023) (lf 123709622493337) (lf 7449927759)))) (node (node (node (node (lf 1335443) (lf 17248936145) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 3441021) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557105825) (lf 122610379350171)) (node (node (lf 5570207763) (lf 210015244632126) (lf 5570207763) (lf 5570207763)) (node (lf 15906218149) (lf 15033171975) (lf 15906218149) (lf 15906218149)) (lf 15637995717) (lf 69825364418591)) (node (node (lf 7969714099905612644488) (lf 3195157) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 99517749035156) (lf 139649252048936) (lf 99517749035156) (lf 99517749035156)) (lf 14027448523) (lf 15504007363)) (node (node (lf 12819095703) (lf 3375445) (lf 12819095703) (lf 12819095703)) (node (lf 68723570860061) (lf 138555109113976) (lf 68723570860061) (lf 68723570860061)) (lf 52232775721031) (lf 16712016103))) (node (node (node (lf 1122439) (lf 1153051262549885104) (lf 1122439) (lf 1122439)) (node (lf 1035920284480454790) (lf 1187973) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 6644359235) (lf 68725718605901)) (node (node (lf 46730922074131) (lf 1148553160883421374) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226791) (lf 12080021521) (lf 12819226791) (lf 12819226791)) (lf 1044953874766004360) (lf 140202699579599)) (node (node (lf 120407060603027) (lf 3178789) (lf 120407060603027) (lf 120407060603027)) (node (lf 991297) (lf 123157785346106) (lf 991297) (lf 991297)) (lf 1712335) (lf 128108474425509)) (node (node (lf 123705863938201) (lf 3277151) (lf 123705863938201) (lf 123705863938201)) (lf 106115557138605) (lf 9076798002144061571222) (lf 7315677259))) (node (node (node (lf 1679493) (lf 17114783959) (lf 1679493) (lf 1679493)) (node (lf 25841543503907) (lf 14630821978) (lf 25841543503907) (lf 25841543503907)) (lf 55531042086981) (lf 121510733455517)) (node (node (lf 117110136348821) (lf 141304224555201) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460905) (lf 15435874321) (lf 12953460905) (lf 12953460905)) (lf 5436448843) (lf 123710025212113)) (node (node (lf 4093878293) (lf 3424565) (lf 4093878293) (lf 4093878293)) (node (lf 33539064487963) (lf 119860995244116) (lf 33539064487963) (lf 33539064487963)) (lf 102157552558725185994768402) (lf 13208364209916567371846)) (node (node (lf 11476967587) (lf 3457383) (lf 11476967587) (lf 11476967587)) (lf 8523358271) (lf 123709622509781) (lf 68726792429613))) (node (node (node (lf 1433759) (lf 68726792364093) (lf 1433759) (lf 1433759)) (node (lf 3020251173) (lf 10200743943) (lf 3020251173) (lf 3020251173)) (lf 56630687883331) (lf 1826911)) (node (node (lf 711652314142883974) (lf 3482023) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12550824083) (lf 125354526933016) (lf 12550824083) (lf 12550824083)) (lf 15906513101) (lf 9445746397716005126304)) (node (node (lf 2214846487) (lf 3227973) (lf 2214846487) (lf 2214846487)) (node (lf 105015911211163) (lf 126458467762266) (lf 105015911211163) (lf 105015911211163)) (lf 12544182333624451366932) (lf 9076870068535266164902)) (node (node (lf 55528894308389) (lf 3424627) (lf 55528894308389) (lf 55528894308389)) (lf 1144019871287689390) (lf 16711950553) (lf 69826438291535)))) (node (node (node (node (lf 1089541) (lf 17248919761) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 3359103) (lf 56627600613411) (lf 56627600613411)) (lf 869299194305052832) (lf 999920078253867162)) (node (node (lf 5570256915) (lf 1720444884026638398) (lf 5570256915) (lf 5570256915)) (node (lf 3154468903) (lf 15435874311) (lf 3154468903) (lf 3154468903)) (lf 15638143175) (lf 140202833862875)) (node (node (lf 972865490711117960) (lf 3211543) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 417815) (lf 117659824472116) (lf 417815) (lf 417815)) (lf 13893198023) (lf 59930162520133)) (node (node (lf 1318945) (lf 3490133) (lf 1318945) (lf 1318945)) (lf 68723570810925) (lf 47834326425623) (lf 1908965))) (node (node (node (lf 11342651529) (lf 203416228479026) (lf 11342651529) (lf 11342651529)) (node (lf 7046766629) (lf 11275378728) (lf 7046766629) (lf 7046766629)) (lf 13624713411) (lf 53332555767837)) (node (node (lf 46732801187861) (lf 141304359002305) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 12885426193) (lf 1450033) (lf 1450033)) (lf 6107553867) (lf 9371954918371161194654)) (node (node (lf 120409073901723) (lf 3211559) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362510377) (lf 138550948364346) (lf 4362510377) (lf 4362510377)) (lf 15101206733) (lf 130307497435301)) (node (node (lf 8264866511433774596240) (lf 3408225) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472861) (lf 1777753) (lf 7449894955))) (node (node (node (lf 918828892453732484) (lf 8121032793) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3959808043) (lf 15301910628) (lf 3959808043) (lf 3959808043)) (lf 14295802051) (lf 139103322218709)) (node (node (lf 7822230220957885309060) (lf 17248821441) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959857203) (lf 16912449553) (lf 3959857203) (lf 3959857203)) (lf 5436448837) (lf 141302345490649)) (node (node (lf 10537361557) (lf 3359035) (lf 10537361557) (lf 10537361557)) (node (lf 32439015923739) (lf 136353669906516) (lf 32439015923739) (lf 32439015923739)) (lf 14295916691) (lf 131407277777123)) (node (node (lf 12013854883) (lf 3228009) (lf 12013854883) (lf 12013854883)) (lf 69823216705583) (lf 15101272279) (lf 15906676909))) (node (node (node (lf 1187857) (lf 1711436585126035516) (lf 1187857) (lf 1187857)) (node (lf 7315234853) (lf 12080021511) (lf 7315234853) (lf 7315234853)) (lf 13893165251) (lf 53332690034719)) (node (node (lf 1253401) (lf 3178765) (lf 1253401) (lf 1253401)) (node (lf 3557187605) (lf 139648178307096) (lf 3557187605) (lf 3557187605)) (lf 8707854109071898132676) (lf 6913040483)) (node (node (lf 4228112411) (lf 3342663) (lf 4228112411) (lf 4228112411)) (node (lf 855787295844155546) (lf 125359358771296) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510599237829) (lf 57731273498665)) (node (node (lf 99517145063587) (lf 3252619) (lf 99517145063587) (lf 99517145063587)) (lf 1144019321196232862) (lf 9150593986187843240088) (lf 16040911023))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1144045712428351662) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 3473785) (lf 99517413531813) (lf 99517413531813)) (lf 4362575905) (lf 12765570287955625001034)) (node (node (lf 1319057) (lf 140754468831452) (lf 1319057) (lf 1319057)) (node (lf 11611234469) (lf 12886007872) (lf 11611234469) (lf 11611234469)) (lf 15503909063) (lf 69825498701855)) (node (node (lf 88520954929301) (lf 3326221) (lf 88520954929301) (lf 88520954929301)) (node (lf 11363464594523139899412) (lf 117659019165736) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449747535) (lf 6913024067)) (node (node (lf 10805829787) (lf 3178833) (lf 10805829787) (lf 10805829787)) (node (lf 35738222026797) (lf 126459138850916) (lf 35738222026797) (lf 35738222026797)) (lf 8117540287063797563540) (lf 15638257893))) (node (node (node (lf 1220741) (lf 15638077617) (lf 1220741) (lf 1220741)) (node (lf 6912598055) (lf 3506559) (lf 6912598055) (lf 6912598055)) (lf 1153027620096835744) (lf 53332555817045)) (node (node (lf 10403111059) (lf 140204310388927) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 16912539772) (lf 11879702699) (lf 11879702699)) (lf 15637979273) (lf 140202833862863)) (node (node (lf 50031738724379) (lf 3277083) (lf 50031738724379) (lf 50031738724379)) (node (lf 1396149972701069334) (lf 136351522422836) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 16040845519) (lf 59930162274341)) (node (node (lf 53330676293661) (lf 3490135) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187741) (lf 12617996332616565440534) (lf 2040041))) (node (node (node (lf 630813) (lf 1859763) (lf 630813) (lf 630813)) (node (lf 792726454291169416) (lf 12885426181) (lf 792726454291169416) (lf 792726454291169416)) (lf 15235342531) (lf 105180088500219139439820828)) (node (node (lf 117108257235091) (lf 17249067201) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702701) (lf 14362484822) (lf 11879702701) (lf 11879702701)) (lf 120410282221763) (lf 12986944728738600517712)) (node (node (lf 1286173) (lf 3457325) (lf 1286173) (lf 1286173)) (node (lf 8120606745) (lf 123158187999296) (lf 8120606745) (lf 8120606745)) (lf 5704933443) (lf 1062977070777794724)) (node (node (lf 2885984291) (lf 3391845) (lf 2885984291) (lf 2885984291)) (lf 9298010295745849426076) (lf 53332287348761) (lf 1941613))) (node (node (node (lf 9961593105864873607174) (lf 1153058410315186392) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 16912449541) (lf 102815948431523) (lf 102815948431523)) (lf 14295867589) (lf 139103053717661)) (node (node (lf 5838659603) (lf 3219847) (lf 5838659603) (lf 5838659603)) (node (lf 417811) (lf 98966247473176) (lf 417811) (lf 417811)) (lf 7315628109) (lf 141302345474265)) (node (node (lf 14832378013) (lf 3522875) (lf 14832378013) (lf 14832378013)) (node (lf 11584834533905444192282) (lf 125358687682646) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14698569875) (lf 135805726941351)) (node (node (lf 1351717) (lf 3539307) (lf 1351717) (lf 1351717)) (lf 106115691405471) (lf 136903762043033) (lf 1135037413527748780)))) (node (node (node (node (lf 1204359) (lf 16040960177) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 3375485) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691323553) (lf 12765570287405265141786)) (node (node (lf 1543675923) (lf 1153060608667254972) (lf 1543675923) (lf 1543675923)) (node (lf 12685025453) (lf 14362402902) (lf 12685025453) (lf 12685025453)) (lf 8486466157489704943750) (lf 69825364451407)) (node (node (lf 88520954912905) (lf 3260687) (lf 88520954912905) (lf 88520954912905)) (node (lf 846776247694688404) (lf 126455112319016) (lf 846776247694688404) (lf 846776247694688404)) (lf 6375989319) (lf 15504023779)) (node (node (lf 10671579287) (lf 3342673) (lf 10671579287) (lf 10671579287)) (node (lf 33539064504349) (lf 136354877866086) (lf 33539064504349) (lf 33539064504349)) (lf 990910679573102740) (lf 16712016103))) (node (node (node (lf 188423) (lf 1071986469257216176) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 1106053) (lf 127005338443943) (lf 127005338443943)) (lf 6644342851) (lf 51133398294605)) (node (node (lf 14161240211) (lf 1153061708850118846) (lf 14161240211) (lf 14161240211)) (node (lf 11745452199) (lf 10201735192) (lf 11745452199) (lf 11745452199)) (lf 1044949476048404616) (lf 122610245099679)) (node (node (lf 10404368998033204142098) (lf 3391779) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 991285) (lf 116560715481146) (lf 991285) (lf 991285)) (lf 14027448525) (lf 13134568224772871192612)) (node (node (lf 123705863954585) (lf 3440987) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021045) (lf 122609976533143) (lf 7449976931))) (node (node (node (lf 1679505) (lf 16712130791) (lf 1679505) (lf 1679505)) (node (lf 1044931881915957384) (lf 14362001413) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1613893) (lf 123709890977949)) (node (node (lf 99516339658901) (lf 141304224751809) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751766697) (lf 15033573472) (lf 106114751766697) (lf 106114751766697)) (lf 119860459299010) (lf 12986944728738332016672)) (node (node (lf 6241361947) (lf 3309873) (lf 6241361947) (lf 6241361947)) (node (lf 8120508441) (lf 138551351017536) (lf 8120508441) (lf 8120508441)) (lf 5839151123) (lf 61029942616103)) (node (node (lf 6644129827) (lf 3359079) (lf 6644129827) (lf 6644129827)) (lf 35738356244527) (lf 66526426865689) (lf 8389501005))) (node (node (node (lf 1302663) (lf 1153058410315186392) (lf 1302663) (lf 1302663)) (node (lf 102266125508770) (lf 1187847) (lf 102266125508770) (lf 102266125508770)) (lf 8412670172895966150788) (lf 9298167940976811278492)) (node (node (lf 118207768879251) (lf 3350935) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170915) (lf 117657945423896) (lf 12148170915) (lf 12148170915)) (lf 15906480331) (lf 9445746397716005191888)) (node (node (lf 8117414157133615939732) (lf 3547567) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399648923) (lf 139652339056726) (lf 103916399648923) (lf 103916399648923)) (lf 51132995624981) (lf 9076870068535266394278)) (node (node (lf 55528894275619) (lf 3482023) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866543) (lf 16711885013) (lf 7449927727)))) (node (node (node (node (lf 1597587) (lf 17248936113) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855876) (lf 3473789) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 141300197728433) (lf 121510733439131)) (node (node (lf 1812127763) (lf 210015244501054) (lf 1812127763) (lf 1812127763)) (node (lf 15906349229) (lf 15033491552) (lf 15906349229) (lf 15906349229)) (lf 13356277897) (lf 105784551419033653416149022)) (node (node (lf 972865490711134356) (lf 3227925) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 846776247694688404) (lf 102266661453876) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027448519) (lf 15504007331)) (node (node (lf 14966579351) (lf 3391829) (lf 14966579351) (lf 14966579351)) (node (lf 68723839311925) (lf 139654620758136) (lf 68723839311925) (lf 68723839311925)) (lf 52232775720983) (lf 136904835915945))) (node (node (node (lf 1237127) (lf 811091) (lf 1237127) (lf 1237127)) (node (lf 1035923583082487942) (lf 10200743941) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 5570650179) (lf 68725718605853)) (node (node (lf 46732801122323) (lf 141304359002361) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452263) (lf 12080783412) (lf 16040452263) (lf 16040452263)) (lf 1663051) (lf 140202699579551)) (node (node (lf 120409073885339) (lf 3195173) (lf 120409073885339) (lf 120409073885339)) (node (lf 335897) (lf 125356808634426) (lf 335897) (lf 335897)) (lf 15101206735) (lf 130307497681093)) (node (node (lf 123708011454621) (lf 3318163) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138589) (lf 9076770979996205891734) (lf 7315677227))) (node (node (node (lf 1417373) (lf 16577781975) (lf 1417373) (lf 1417373)) (node (lf 3154485291) (lf 15033171973) (lf 3154485291) (lf 3154485291)) (lf 11953868503918561476612) (lf 139103053766861)) (node (node (lf 6641530511650192507012) (lf 17249018081) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7084346957107568115856) (lf 15436226662) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5167996997) (lf 141302345490653)) (node (node (lf 6241361941) (lf 3359031) (lf 6241361941) (lf 6241361941)) (node (lf 33539064422427) (lf 123159530176596) (lf 33539064422427) (lf 33539064422427)) (lf 14430150867) (lf 13208364209916567371814)) (node (node (lf 12013838499) (lf 3506535) (lf 12013838499) (lf 12013838499)) (lf 69823350956079) (lf 14564384981) (lf 13429788191944442740780))) (node (node (node (lf 1695903) (lf 208915598770268) (lf 1695903) (lf 1695903)) (node (lf 4094009387) (lf 10201653272) (lf 4094009387) (lf 4094009387)) (lf 56630687948871) (lf 53332690034775)) (node (node (lf 963853893275631750) (lf 3514795) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 837768498751226002) (lf 126454038577176) (lf 837768498751226002) (lf 837768498751226002)) (lf 14832738501) (lf 9445746397715736690848)) (node (node (lf 4228128799) (lf 3342661) (lf 4228128799) (lf 4228128799)) (node (lf 7010609527555859234970) (lf 136354072559706) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 12544200348022960848916) (lf 9076870067985174806694)) (node (node (lf 55528894341157) (lf 3473779) (lf 55528894341157) (lf 55528894341157)) (lf 1144019871287689374) (lf 15101272217) (lf 69826438291503)))) (node (node (node (node (lf 172037) (lf 17248919729) (lf 172037) (lf 172037)) (node (lf 3154452519) (lf 3383707) (lf 3154452519) (lf 3154452519)) (lf 1153027620231151792) (lf 999920078253801626)) (node (node (lf 10134659219) (lf 141304358953183) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 15436144742) (lf 4228243499) (lf 4228243499)) (lf 14564335813) (lf 123710025195679)) (node (node (lf 1269787) (lf 3227927) (lf 1269787) (lf 1269787)) (node (lf 516135) (lf 119858847760436) (lf 516135) (lf 516135)) (lf 14966972619) (lf 59930162520101)) (node (node (lf 35736342749209) (lf 3359063) (lf 35736342749209) (lf 35736342749209)) (lf 68723570810909) (lf 12617996333166656897094) (lf 15638241449))) (node (node (node (lf 6198790635083801870468) (lf 2023651) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824421) (lf 12080021509) (lf 97318121824421) (lf 97318121824421)) (lf 14161584323) (lf 68725987057741)) (node (node (lf 83417800140907063963435012) (lf 17249067257) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 26941189365801) (lf 12886089792) (lf 26941189365801) (lf 26941189365801)) (lf 6107521091) (lf 9371954918371161129118)) (node (node (lf 120409073868947) (lf 3162411) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362510361) (lf 139650460008506) (lf 4362510361) (lf 4362510361)) (lf 1843409) (lf 1062977070778040516)) (node (node (lf 8265006124671624773776) (lf 3440993) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100905971885) (lf 53332287348821) (lf 1630363545496207434))) (node (node (node (lf 253969) (lf 206716307046488) (lf 253969) (lf 253969)) (node (lf 3959775267) (lf 15435874309) (lf 3959775267) (lf 3959775267)) (lf 15369543875) (lf 123709890928797)) (node (node (lf 1237015) (lf 9482770506747171569856) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 16912621692) (lf 3557187619) (lf 3557187619)) (lf 6241787981) (lf 123710025179297)) (node (node (lf 12684861595) (lf 3391803) (lf 12684861595) (lf 12684861595)) (node (lf 11584834534455804051498) (lf 138552693194836) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14698602707) (lf 131407277777063)) (node (node (lf 15235080355) (lf 3359083) (lf 15235080355) (lf 15235080355)) (lf 69823216705567) (lf 136904298930391) (lf 16980484301))) (node (node (node (lf 270353) (lf 1711436585126035516) (lf 270353) (lf 270353)) (node (lf 7315365933) (lf 12080701492) (lf 7315365933) (lf 7315365933)) (lf 14430036163) (lf 53332690001999)) (node (node (lf 18143619768341) (lf 3195149) (lf 18143619768341) (lf 18143619768341)) (node (lf 33538661834789) (lf 98967321215016) (lf 33538661834789) (lf 33538661834789)) (lf 1695823) (lf 827491)) (node (node (lf 6375596059) (lf 3162443) (lf 6375596059) (lf 6375596059)) (node (lf 846779546229620890) (lf 126458870415456) (lf 846779546229620890) (lf 846779546229620890)) (lf 121510599237781) (lf 66527500754985)) (node (node (lf 125905424130211) (lf 3375481) (lf 125905424130211) (lf 125905424130211)) (lf 1581121) (lf 1794139) (lf 17114718415))))))
set_option maxRecDepth 524288 in
private def p2458539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f3a6aac5210a2a20ca6a9c7ff1aa314d44194d4f8372046a6a6c5f70ded352e1dc83129a9312143b64d478706211c1894d458d421bba603c7fd180d350e3c8876e9977059c27d8cba9a830b5420f4d3f88be1d0a69ecbe910bd34ee2e08c949a7320d4156882a9a6f23c44de86ca9a6b23c4500885e9a6707f4698c22b049934be0e983109a5b288c695ccb310bd34a62428d278ff61db2678c7c70e7d336e01e811a99a719dc3654cb187b6333a4a8cc571401218e149805c90c30f5444a459794c6165c3d38cf11a3228da2cbca6319e228dc06f8a2b0042007c2cb8cb110862144427884d10c2218c5278a6b05b60c8419583291476291c46d88cf14ae299c6678a1d11f6254418383830722290c01e811b0826106c1bc8251049e075415782389963349c694833d19b530662f3886c8ddb21dc375cc4d141d165e5318cf1146e28fc658884110a2213c426886110c630645358a4b1a52293c2a18cf1146e037c5158023003e334c19885970b7e28ec6908a57143a00f446688fb0236299c4ca86eb0dda15da658ca63196234a646c8a469963298c6938865066232c2693ccf11a1e28da692c7a110d9348e3408d2187aa225a68fcccf1a3b30e42cf4d1b940a268a68cc5fb10e1345e5ea859e9a2b287c4cf4d138bf621aa669ccf1146e334c5358d11909a343e2fd886c99a733c451b83d51a1e21b460c8a4b192a265447d8a1d19a5343e2f985f91496295c64a8bd1199d1bb63188a5302361b8c376861b096612d421e851d091d30664218a31003a034c60c83131a1b0a4c18a4d0b98362712622ca5f188a296a684c83f1a0f082c682c79f0e81340e09f80b08a0f14142834d01890e16ea678ccf10676298a644c023003e322267fc2ed07460c4267ec2d5083926e64dc88ef80ce23bc4884cf181ca33c267dc39106c133e62a586770c1133c66788a4e99ef178c67ac85110d533c62f18cf099e7265c50989bc99e3214443687ad066e28ea677c13f070133b63ed805c99d70ee44454ce98fea224a673cc4d138933962de8c70988b008c0108c4499c711ac39f4ce18fbe20d266fc7db106933763ef8cba99b71eb451d4cd99756266266bc6fd0ea9335637e875899a7225c46b868114ad33463828756999f1a0444b4ccd900622b2665c4870ed933264498cc7989a26ea662c2b500f52f465e88a1c99871e3c4334cc18aee292a65fc6850d9e141e283889292a7284c4a94cbd9426271a65dc7e100b932e661b8894996f1fac3ad4cb588ce1612659c8f3140524865058920996331c451d4caf83320fea656c4870b6d32ae3f888949247283449144c389861132654c681194f1fac4494ca58b3e14444494ca391f6287444b4ca185aa109264fc3af06f53256011801f192932762fa886a993717d437b4c998a6e20c264bc46d00b932562a1857499270e2c43d4c918f42219a647c4610b0932363f2805c98d721546354c8b8f2e21a2644c63b0af10a0e17683a3083a0ddc1888283054e321e0ea826a98bb1eb462e4c858ff222ba641c665110d320643d8c7f940231f65098a1098f717644354c2d8046007c6164c798cea225a63bc7ad18a931d61f48bba98e723c44e84c718f5a21b2637c7ad10cd31b633d889698d7155c2ea86a30b6931a62ee85b498cf1abc2dd4c6585aa109a631c7e90edd31863d6886898bf242c3fb806698bb178c4374c5b85aa093a4cec3bb00b923de47b899c98b3272c4f7899a98af284c4cb4c5590a2314e2f1886c98a3082c1244c4f93fe313650f8a1c98971d54624cc1b13fd311e35685ba988b1bf4396495d91f62572621c2d91079310645e8886987f121c6154c3d88e230aa61dc4770b3e144c3aa4c39934630de5028a22986b23644344c33890e1dca618c7eb11291a262a58689185f11dc2cf4c2d8a8a15d2615c5570bae16da614c7f91065309e46485dd0d461bda612c3b9084d308e46b8866984322f460fc3b91111307642b84870f2a178c3b988450b6d306e50f89ce9833210c42085890b160c4c0b68c1789ee017260ac6fd0e55304e42688c10bf221aa608c46d0b020c5c1db8c0f876a01725f8c4ed17e130364bf8a0b12e1302e3a1874109f21f7402e4bfd8a4a2ff2604c22d0f2e1dca603c7fb00f53016427884a98071bfc3e487be98031bfc3e48bb70f7e2ffe50789df943e277a5fec2b900f52fee42688bf11592fe638b801a97ef1bfc3e24bf589de0a2c02e4bf384d20e025f8c4ef110d2fbe132837c97db0fc41f7807a97d71ffc45c88ac97d3271c5098a0097cf03a40738be297cb27bc4ea4be3844a089c5d8cbb1000d2f86059857297bf21541f886b711692f761bd81990c392f6e09f861c97b30f9c1bd4bd791ea272a5eacbd1133d2f4e472800697a323ec4ca4bcf8cae01725e6c2f305ea006a5e5c5e50b6d2f264858bc78092239c47f4bc591c2001a5e1c0070092238450588fc92af287c4ab4bbf977e24225e0c99f11f627fc42f4bbf9416261a5dec8ef131d2eee17683a306f52ee61ed8894976f0e5c43c4bb5890e16c25d9c4c908992ec603388e5141a242a5d7c90b00cd2eb643b8bab91e628525d4c5610ac6006a5d3c22d0ee52e960fe83149747034c2c54ba188d616125cfc32f066a2c625cecb670b8a2df25cdcb9b173a2d4c2e28b56973b172c2e08b6497372d745b585bf1701) (q (ReplayFast.packedGroup 6 0x36166c2859e91fb194c30d48f381ca1682471c7c91bae232c56f40dd81ba2abc2fd80dd155e370406e8aaf1b262b6c43280dd155e17c45618543016623cc56f871b0b7a022c044808514e6013451a88e30ef21e043bd8db915662b5c1278dc503a62b8c10a8681018a006c24084af089e15d44ca88fb133e28742d08321199d238e56185430dfe29bc518807d10be27fc50088fb11e2267c50e8997138e37342ba872b1bc2189431e84530f8e1f3402488fd1c06238c57189790d02224c2cf87f10fd611ea479c7c911e617c456148f391e637062fb8ace91e716f431d8877142a23cc4cc8dcd1b27179456340dd8166376c06e8adf06762b6c2fa8acf1b26178c56385bd10ee285447989991b8237362a185729b2718ec6e0496d83421b3a47acd3d0e55037638d80fd12da23d406e857f86762b6a06ec04b146a213445b888b0afe037406c8015002e0294178884b1b9a1c6247ac8651bb6364c37f80fd12da23d46f98e07111538262f78ada9c0f013c0258e069be71bfc43280fd12da376c6c988f500da01a4027804b146a222c2bf80d9002e029405084cb0c461b0419d8df291eb23d456589cb8c9a222a47ac08b010e01b403485ff11ea15fc2ea86c30de923d62ff8ae301661c6c2de808b010e02140368069009e012c51a8ac301b2151400b846f0bba2b1c361868b0dea18942b98995133623ec47a899f1396167c39584710ef212ba703c57f0cd538164ff88fb143a34826edc7c915be376c6c9c8cb11a6364c56d4e018996188a6efc3d318d9376e4b687c70f922b7c6e9808b011201b40358dd71bb620c26e9c8b9111125b64b68adb1ba61f2456f8ddf1c01311e42a8c469c0722e44434e0192da380456d4dd392da2b6c4328dd31c030d1c55b4dd387061bfc1868db90e5627244798a151ba6377e1dc8d929b73022404287790f020944559496d9b72377a47cc8f912d937fe26586209b730e0c6dc80fd11961e9c2c8871b011602140368a73009e012c51a85ef01b2005c434846f109e123c2574dfb8fd61d526dcc0b30b7a2b7c3e485f5159e36e46e04df18d02224a6dcc5430c7621fc2b948659b722b6c4328df090ff336443f4df183ce37c46fd4dfd8bf62aba6fdcabf1bf30cc45594df78bea2b3a6facbab1ba137ce2f18ada90cb36e456d81e71be22acc0fa8ab719fe21943bc8df290cb079c6dc8adb1be22acc0fa8ab719fe21946f9c8d91b6f0224043806b00d221a4212884d07f921960f38db915b637c455981f5156e1c6c0448087009e0134432842707721f9c3ca8db915b621945598db711e2274437f808b011236cc56b4df1811202143d4825097572eac4e44db98b7a36dc4788a011b7137b63bd885e9bcb1fac3ab4db983ce02240428dd9156636e442f4dd98f02217a6e7c54d178936de6ec8dcf15b637942c88db7156607d455b81e71bda021c042806914e6034c18a811305e203ea6eccdcf15b637946db8ab30f0207d455b81eb03e627cc4e38997158637846ec8acf1bdf17dc6f6c34f155d376e3c888069bb31bfc56185431886079c2de8ddb1bb215ca6edc6ff0a86310c2de8a6f146201f431d863d15be012447e88e311c2376c1888453075e001c55d82eb107937ae5678de98c7621da6f2cac71bca379e2f28aae9bcb36dc5598dcf069e2b6a6f1c2ef05e2006a6f0c6ff0f9611543944dd5809628d4188831905e203626e7cdb7156607d455b8a1113e6265c0f38dcf1ba9377e2f18ac69bbb232c4344ddb8dfe150c62185751bb302cc18a4dd58bde178c5618ac70a8637526ebc08b01121f1c41a4dd58dfe16f42ba8c4301660c5c1c18dcb15760ebc6e9cadf1ba31f2443c4dcf9b6e2acc0f581f313e6265c37f85bd14de28c403e85e3158e17bc2fa85fb15862b3c557845508a6150c6e785730c7a012447e88e311c2001c173883c9b9f29bc518807d016a02e45e14dcd8f1e37126e5c2e31079239650688e497a7022c0428799090e12ba473c8e708a62f4a6e4c1a717932f240334dc781ca168a6e2c08b0112013c02687f91852370e3f3882e9b8317bc5614dbf8f8a1f0426d84c09b7b1f1c6ddc7ab106936e63bc82509b6f079c6dac089010a1eac1284db3906236c63f48daf84461d5a614c08b011222e46144dad84462aca6d5c8fd009136a604580890ef220d26d3c32f15b5369645e84269b47367c56d4da18032132a6cfc32f156d36764d085a29b372eb45014d9987d2108a6cbc5431b2b02ec2b94d93869a2afa6c8c5f515b536162388d84978b238c5e24d8f8bee2aba6c6ca111b171f2443b4d359a6a265a6c4c39710f5361e3bc8d85889e12ba6c1cc590ae1360612c825f0c12181c093812b097e12e45e1497f941625fa6bfc43d09d611ba6bec5590c39320e4698d7b133a1f7c6414d7b911622243338cdc9af321ec50788fb143a2ee266fc53d19bd35de05480f4933b0ef44ce4d7589ea13c439f4d738ffa08c43b74d6f9ade35c633087e3110d35be64688871112198c4ce4d6d915a22c41f68bfc9a4f12346934d6b89f6017433187e69ad3215c00c848b0eda1dcc3fe82329acf178c2fa8b649acb13dc2374d638ffa20ca6b0c04d009e022c3f388349ab70eec3f187e51ab5357e38787429abb0eec3f087df1ab72f3c02e8d59877a222a1ddc88711120eec5e74d57831206542114bcf8cb2) (ReplayFast.packedGroup 6 0x36365098d8c9d53155c42b8bb49d4f1fa444a4ea38f121dba749c6e71d26013c0258ea30ce13a963d08e9a9d471e7474d4ea18ef23a6a749ce930f3a392274fc4710b3d3a7646686f69d3711ac045808509693a666d6875692a3217c4a885709d2f21542d84e958fb2022c04488cb0f3620d2749c7d901160224025804f1d261c3c3c3873f106a2344235866a9d271f64045808900d601b440388b91d153a462ab85b09d1f1c3c105878d0e8538261e988949b23215445646e79c121b9c6c84e8d8112021c6124e8b8f3a20d2744c6ff0e55243648680669d0f366c42f4e858f0e1cfa741c33b1b1d1b9e704804b009e1b9c33885ed1c451b9e3738e0b865e382c55b4e8191e62aba704c04b009e19ac2f88e231c1139fe3ec8dd29c43022c04487791c4139f666386ca9383270c4e04e7b917e39c273bc45d0b152ffe5ff87c09bcf09ac1be4c7b8902113247dc017027e3802478c8550b6902ae73e8abf015639dc56d8de718f623ec56386750c4a01b40348e7b0dae229456786bb0c2a23c42e38aaf1cca39fa478cabf15be3a0474189bd11e22844649887b15760e0c7344e65810e02147324e83810e021436581a9155e39962f78e649d032afc73fc329156d39ee63d8e771cf62b6a73ecc7b1cee2b6c4618e7b909a02ac2f7886a9cef39dc7114e798112021c20e88a5084d39de6cf80ab010e021473ac0d30be20472739c39110f539c64638e6f9c522b6a736c33515b539ae4788a1110ed395e68a89ba9cab1e9c4194de791f602ac03680690ca6197435d4c7b91f602ac03680690d82192436148fb815623ec6f38adb143b214463d48fb9caa395c33a862500da01a436b86bf0c2a379c56d8adf11b22b8c0358069157e0fec6908a1d11f6283c43d8383072e0e2c55b8abb1cd30bb41bd4e67810e0214197833b156e2abc2ed8e6581a60472731c6eb10f5398643b8e5f8dd6224a709c08b010a384a72ec6cb1cb721ec72ccc7d1379395e055806d00d2194c32e86be9cab012c02786a30d5a19bc0558e5515b6379e71180ab0bae022c04380851bcd395642a85d9116e21aa6e0c4711b81394e066831698532b5c3c88c289bcf046c08e85af0b0612b2201c4030d9536966e2884a8da707d460a40ab809e012c05586d30d461ab433546d39b4a02ac56186750da6379c5674e5183ea1cb2727c5e710d539362e5885e9c97082c1284de795c6379c44987e90fd62b5c3c88e49811602244198881105d391e045808911961e3c4194de7943a23ec4ff8de715b639164658cf69bcf172c42f87791c8a2b4c3bd8ad7090e379a722c08b01121f6441a8e4391a638a2720c7c70e51379e045808510be1de419d8de7096538fe0458085090e1e542f184b29c7b173470b4e258ef21e843d68ad315661bf46d746d381561b4c36b8e251c7733d456d4c73844620f43ab8c7313e538e65118959940a256271bca231c6728144e94e31944e23dc2b84e259b3e1b5c6d28e0b8112021c19a8c25157d3696055804f009619cc34c8670815701b403480ab1c4a1b02055c04f009602ac339869d0ce102ae055884d113e22a456d8089010e109471440ab80d238947058a73015638c456d85fd1b460bc407d8089010e021419a8113157e0c2c6d24e2f870a0d823aec7a110d102ae055884b00d201b471286bb0c2a382c33a8089010e38cc45e875d1c5e38dc56d84270772367a71bc8bd0112021c213886907721e8c55b832b156538be7178e370f4e2b6a71bce251c16216c2fe8ad3010e021406e8dc51c6e044a4f8c8fb13e220f271bc06914e603ea6e2c015002e1c623aec8bd10961bec5618ac7159e16fc2a1870f17f22b4c06e80b101be37143ae88af07d22aec2d08dcb1c6b268450989f29c6738a456d8e31916e1e9c4344d379a6e265a717c08b010a38b42238441095d38b6045808500da29cc0278a35091e11bc2574e2b916e1de44344e29866a2afa713c0b302252fe65398a350e2a2fe2712c6d31c15388641988350ff21f6456b877b15a5382e7058adb1c2338447108e2386762aba710c087010a046a705c06d00d2013c0258e0b0dae1b0445b86729c172b0c0428e11010e046c557886b158e170c2a186750c4a01b40348843109a1b0436188f30c9a267c56f88fb132a283c6e68e0b1c3f0e0c43d4e1d87460ff268bcd171b99381e2e18e069c3703940d485a1133e23ec4dd86ca9c3316fc2a18e069c2f06a43654e1581f6027c08e4e11810e02140348a731c22047407c4e138ef212d2708c06914e6027c07d4e0f9a2a27fa706c4710959382e05980bb06262ada055c611009e012c33586d30ce201a403686c3117618940554c438b86150c47940ab90822b0c56385430cea021c0428e0b155e383456d85c1015602cc6e68995023623ec06f8c428157021c042806914e602aa706c84110d502ae08a80ab01f5382e19d886b15b5381e05d8dcd1bef265407288fb1887267c2d048e38dfe21943d388e30e56271447d89f1139e37dc426871b01160224042804f146a22fc6e2883315ae1fa43aa84710bde12bc561846f087e150c2208c43109537de6fb8ae30f4e219437f871b0116022434088e30e56271447d8a1d1c0e20cc3f48df09c0f022c044804f009a232c44987e71be71fa44174ddb8a8615c26ebc1d9109537063f487549b7321346c9c8bf10d1))) (q (q (ReplayFast.packedGroup 6 0xcbc58d4f0d98ee2d4a785c32d15d93c260c3815b03793c1e5ae8b530b7a2e6c2e48aed007a353a782c7a310d13c0e2a58b549e03237477fc53f10653bf65618a4d084a10744698383074e0e945af887900ba1f1c29d882e9df733b441a4ef988d21cfa77bc32f16360e8c20e4ced8fba33b26d2c0af1b4925e650589789deb0b8c1ed83609de71564329888b1afa3bc630d829702be2fc402e43f7890a1dca1fac3f700ea0fd20a9ca15137e190443d81530d953bbe1f18cb98d2a225a4e9ccb913a53bb6159826a9dd7199c332805c9dd31984331805c9dcf19fc36785030b3d3b9602c805b07853b8e42688bf10cd3b862df8dda9dbf0c54188816901b13b3e01587429c9322fc67b49f393e620f271ac1ff0e81331601c8cc49c4f20041f788ae9c2b0b2c40088329c17009c015858a9b971e6c3a34dc7851e0f0a5f6c07b17da1adc4584db3954601ea6c7c1950b753616426885516d5112630e861f0892132a537cdcb1c6a23ca484ca0b1211271e21e84ca934717bc5bb499f804e05a466e4999907a38d42cf4997804e00ac2c645fd84aa2b7c64d8adb15a62fe437386250bfa2b3c3248ac30a86170447087c910ee285450289990ae2113c19d8d8f1c2517f612a8c9b17f21644025804f0d8a17f433948e19d56217a2fecadb010e02140348a7306762abc2f88e1484ab326c5fc85910dce02ac04580850c4a19343298acf17362b0c2a1825515ae17f43bc8ebd1c922b8c3f486811126288c5028999134636142b845fd99362b6c373864d159e2fe43298ac30a8616445cd808b010a1894726895111c227fc2278aaf0bfa287c256899f08e2371a470cad717f21b9c3298ac30a86164464d864d17362b3c56d86251c9a28044ff8a13143e265c4cf8573138e1a044708ae293ab11c477049c78166021c04285a101be044a470c0ab1d7909565fc86e70ca62b0c2a18591193619345cd8adb15a629bc03e8a310c4a1dec37e82551bda254450389ff08a627bc50f8ece84ab1b9c3298c9b0c9a2b6c5678ad30ef62b0c12a899f143e27fc726425597f211c4373865319361644326862515b62b3c5cd8edf0bfa2b4c37e877b1586150c0458089010a382c55f8ded12a22804503844f08aa284c4f784af138e265c4ea857304aa2b8c45c87ab10ca2acc39587c71b65095656d8ad31bda280c50289bf1402284c497847508ee03f434085a10d8e1b2c04781a3034e1bf4537807d14621eac2968ab3130e26245058a0d11c2242447f8915000e019c02480bf043a07bc16f825503a1382e373865319362fe42c8864d0c4a2b6c5678b9b1dbe17f45698ac30a86021c0428e0b15c61a046f685a11402037c50989971c4e15ca705ce0b15b53b7e5698edf15853b8606f85a29dbf1bf43bd854314de01f45188ded12a2281c4ff844f08a627bc50f8e0d1d9f27544cf8c3b0eb22f9c2d14e159c2a046a75dc0ff1b99390e45b884d1159326e64d8bf91d2a2b4c721884d1d9e38ac4714e439936390c3d38eba9d9f326c42687a71d9d326e64d85ef17f2390c64d8591175b1e9c74949c9975a2722706c08b010a383276ec84d15c5326e055808b010e012c027867311ae326a6f1ca3514e6378a752c5ef1d493b6e66c85709daf28144cc4e438f2a213c721886c9d9f232c4334ec7940a2722721c04f1c76012c2fa85ef0ce538ee4278e258f4e37726d0c9a71386289c4494bf9958e3b1c56d85e31d8e2b6c5fc88cb158e3b1c71d4bf997f23b1c56d8ac70096013c2ec85df0ce52fe65638ec715b62144373855f015601a4025806d009e16d47218ab717f202a4712814105ee36843114e7b918621aa712c6e71d8e2b6c0558ac710a2157c2d88089010e28d45398bcd0886188c1b78373083a0ca455f4bf98c4a1b9c7638adb15be02ac56388510abe16d47678e4301160224035804d00da013c76b80ef10962fe456b8ea515a61f9c3e48877142a281471288070f4e20ba712cac71d8e2b6c42880ab1cf6219c6c887e91c493b6646c8cc29daf2adc76ac32d155d390e3738ecf1d8e2b6c0558ac710a2157c2da806914e601b40278e651c8603d2769c8d910d53b461998abe9d9f02ac7638adb0116021c025804f0ce6235c37b4ecd8f4e21b2728c6fd0efa3942763cac7184a3b1a754c5d71d513b2e567864915853b1e76380ab0116021c025804f1cce0cec3398aaf0bc21bda764c7050fd636ba763c04b009e399c19a867311ba2afa762c0cd062530960448087066a0cbc55f8ab711a63092761c5dd0ded3a863bd8ad30bae3a82760c20b048d3afe034804b1d3b02b40a04e6f814e0dea705c8bd1c15390e00b80a71c011b9e055808b010e012c02786e71c8619ac33886f71d3a23547374ebd91721fe442988ac9d5f2f944d24e9381160214539806d096612d422e848e9c873a4c56d8eaf1c86382a627c85f189e224a721ce9315b6390c7574eb985ee212a75aca03140a288c6534e938dce3ad47498ae31d3321344354e2593a63892749ceaf0cba2b3c565867b11223ad47498ad30dce3ae46618ad70dfa224c5118a0513a63a6475dc06b00da201c7244e998ef21ea474c4cc3909e330a75cc7e91c8e3ade3f58ad6986f20f44498c3713e93ad64658eae9d6738dc4494eb18f2a21b2757c6e70156022c043804b009e19bc37b8ead91ba235c7374eab9402) (ReplayFast.packedGroup 6 0xf941f3807b079629344288b5305aa23643d48d55140621c43e38d271e5e2d7c4f285f516ad27966678a211426284443b86250c563d32208c28315162b0c1f283e700f610444f282d5180e1e4c6a849e5882227945ab8f6b16ba3dbe197833b16362bb41d18f6d837231927b5c7a91ed317d44374f2f875232ec21349e596b60a0c1f48b6115162b0c1f283e700f60f2c7978b5d0837106c36289e49e5f10446304d278a4e14644194a03905a146c41a44118506280c3c98ac315160f9c60388d916ba104c206841107ca01ec6a482830f262b0c54583e7180e293442387170e2a006c1418a8b15860f941f3807b0a6a20bc7ae837f0142029c1898f0716360d1c5764cbf91e62bb2501c8d916ba106c14188d916b60fa45b08a8b15860f941f3807b079623744f2cb5716ba1eac29a8c31144628145018ded0b7a2e6c2e8848315da00f425949cf998e1b3a141c2d50505242e4f789e48507242c1d18b1b0506273c693490b9a820a0e4858419082e0a0c65f4bbd848212ba141c90b07462c6c69382830ef2213c5de490b91b22d745618a8b1a4e242c60382d5083a06b47894f2187c22252629c84f18a53bee01e811c9a4f0a0c3bc8ac3149a2d6c7978d2707460e9c1d28b1b00ba3da45ae877b05aa14ec77d8b589a4f3cbc6a049b790ae349a485c2d5136e0e945618a4d074e017448582830ef23d1a4e7c9cf1e41332e42b8cca9ed33cfc78549b785aa26da645c84f191526de20f890b85aa23645ae890b136d25565028954936f3cbc46e82830ef22a2c5618a4d136d3d8e42b884a9eab1a2c5aa4f2f91b22d741418b5b0ef6106a4f0ca1313c13bf60ad84209def214c45749cf909e3bf4797490b88323bda47fcf570fe2019c4858a0d11fe3d543e887cf009126de7b1882f139e3ce41178f5d06f2211c42189b6939f093c01e89cf108e210c3b74f6385aa14d420e8f63108e0dec4e78187007a01ec117824e9ec73d8c11787710936093a7b1c9b700f6210c7b14f6784ca0aea4dbc76f0eda3ce42428481136d3d9623487469ec7061c1bd4f6183260dea7afc54b16a532ee4448cbb1115242648480669ebb0a2c1354f5b90aa1a8c4584f59833a1b427abc641073e21ea7aac87910ee0e7c1ce863f00913d4e1f18bcd8d0e225a4dbc07b179a26da7a6c61b16a926de7a6837a920b01244db89049ea31a2c7a7c54b0b3d3d3609c801a9e9718ac5aa4f498c3613bc41a4f47905a13d44194f45831a10927a1cc7d13413cb637e8b5891cb23940034f198e7e11a43394f1596b62fb63f58b6092eb27f44ba428385063c7458d8f151e150a0e78a8aed05063cb24b9c989141a25ca141cf1517da210c1418a8b1586293442787ad10e217d416a841f084a0e8c1d383a51e1206f41c080751e7a3c641244f1585aa3c527a0c3a911113c561418f3f1e2a2d7279fc7ad1a312fb65f68aed1e5a0a0c6304f2f95da107c1d18f2e97db0b545f64efd8f5a17ec4374bed8506107c1d18bed163524463d68d0e850724444218283082e23645ae8efd06263c3a79ec1d504293c1e01e81129dfb24444218283082e0de41bd82cf05922934050815d01b633fc0fe826a88372d6478e8f0e850723645ae8f13083623645ae859105063c1c42f8a01142628444888843007a231c42c879904a2093c0e98767045e3bf420c83791e770a1c1354f3983ba076c1bc491185aa244279bc7e91e6b11c43b64f33807a17ec08d4f318c5621da488c7ab12220e8c20c8b1b177a32fe77b8b5c990f03945764bbd9a1e3c2a488c283083616445608a89083a067446c8b5d1e0e217c5018a05137e288c4638b6111a623745af8b571be21a0465f8eef199e0a9436786cb00ce18fc4888bbd0a59313e61c88f2975300f425a43778dd621e2141c41b0b222a2c14182c9059e105c5d480fb031e0ddc421837a86ef0a0c16482cf082e2a2c20d8591175203ec0c78377163603dc5f6c7ab1a1e3c821bbc2ed06ee321c67f4ba9802a0bd4053826b06ed0a0e3d5841b0b22231c5b08c4f16b62ea4427828297532d84545841b0b221eac5ae88dd17362ea442f87e91402284c5088efd031210645f680fa85072a2c6878aed01ee03e4053818905063cbe1968b1a9e4b0a1c1bc4c4f8836236446e87eb17532d742c88b5717361a04627441b85aa29345618a8b16a6106c5ad8ba915da3cb442b879918a52ea642b8799090e179401e8251049e12cc0e9822f175216dc2d880f10a3201ea20dcb531e4a106a786c2250e121d5a62ec85118b9106e20d8aed1e1a3cb619d8b5c9e5719ec6534bbf8a5a2efc0334e6f8cf6313a2d9c8410b65273e1bd8f090839106e4e78b53149a00f473785e5007a046c3a48a8b083610647938b5d0f56093c12881d304720abc1978b1b1e530bb41bc4f2790a231c24e7cb53139e3c9678e8b1b1e163c7458d87a50bca3c84791c85110d93c861978b5c9e3f117c39f4f1d841633fa78dc383083d39be16a87ab083e094412783a3074a074c10a49cf9e1a2d744e78f1297db0bd473749cf96b22fb45b086fd16a62a2c52685e5007a03bc16a87ab04a2093c0f3821903a6006c23f84b1089e1cb44e28a1f0fd6273c3ab4f1983b608e278bc47f0b612fb65a988551e1a2d745458ac3118e22bc45886b517da0ab478ac41f07463c3a789c33b15d93c4635688b49e1f)) (q (ReplayFast.packedGroup 6 0xb7419e8f8d144628845138ed7126226444e08fbb1b993ef65cb8b15068a2caa7ddc7010e0618243658091029602ec5e28129125606aa7dcc5450c4e1b1c365850700ce24b40d5814902a218242b98ed7135d3ede37f89f0922b248c5d74511868a2c6c5908b23163e1e0431385451c9a39bc50089ff1412315c4c88d15189a2704304889702520f7458d8b2114fa2ad458f8b1d0c4e15142cf85730d9618242d0851102a2024407f8baf122a02fa7dac54b0b413ece7d9834b06822bfa7d9cb03068a2c627d8c339065e2bfa7d6cfad1f5e2dc43458b649f5f19ec3408b629f5b2e145b7867716f53eae5c0862b16ed3ea628c852309653e9e7c384470b6d3e9624f84a5105d3e8e4fc8fa1866a28127cfcc7f1ba13e7606a83b706253e6e19d833915c93e664208583087a18827cbcb8d0f022c527cac18d03793e4e23687449f230acc15b81e49f1f08c43bb4f8d96763dac5cb4f8b9ba22e227c4c7910ed93e1e01d80370b6d3e160cb80f89f073dac5744f818a46123a6f2c7051bc93dce7b58f729ef73dec7bfc7c917193df60c981409ef73dbc5c64f7981ba2b4a7bbc6ff1eeb1f243944f739a422cb27b8c9ed1edf1bfc3944ecf80523b3a7b5c3db112d3d3603a86c08d7b00a401383148d731af403b86b89e5f01cc03786c0951f2a6c5474e2b832e03ea710c7150ed935be177884b03b20c426b4c31306320bbc1084c0986620ccc5724aab8012002c17b4a9f96fa174457a4a9b95362d942e48af294c3298454f8876954f162c0b5858495470bc42ae884a953f21e41c88b210c562c7a54dc5c50ba22bba54bc0d3022d2a4e4fd85c5003529ee00a82f114f52a3e5c08b6b0b8e2be2545cb21163a17145934a8780b20502541c029004e0c6253fc03b00721dda534c1d514d129ee0668a77862a0c4c149821094c3298443b4a738bde3ac2538c5ef1a4929a6143820e94c32cd43158b3294ab171c4794a3583e63052517c84d1c5528ae38a8d68943f23546b7401b94a2006a505ca4d141528165248a0493fb29a44fe49fb94b227ea4fcca6513f127de53689f693eb29044fa49f3947227ca4f7ca6113dd27b652e89ec93bb28f44ee49c3948a270a4d8ca551361284e4278c0880f728d403d49ad946a26b24d5ca33135500d60128034805b28b4016496b803a25aa506c0291e5d00fe012803e80f728bc03d4013802601ea008c01100f5003e007807a80372a3c00d4a0b9516006a502ca87003527f6553801a93f72a5c00d49f99546006a4fbcaab003527d653f801a93e729dc00d49ef953e006a4f6ca9b0035277653d801a93872a0c00d49b19526006a4d6ca73003526ae538801a80e301c400d406f80de006a01dc03b003500e601c801a806b00d400d402d805a006a4b5ca2b003501ce039801a806f00dc00d404992d60122003c96b000d246e4b5891a80cf27b403348ed93da23b2475c9ed11d526364f6898c91d327f447449a993fa27724d3c9fd135124e64fe8938923f27f448f491793fa245a4c0ca0d130125065068940926f283449b4915941a2452494ca0b125124fe505893e926328144984993942627ca483ca13120d264650989ac92bf284c4af496f943e26aa140c96f0501240e4b78902830b25bc0c2496792de259a4a4c9c31361251e4e189a6921f27bc48741d193de074241ec9fb107924ce4fc883c926327d441e492f93ee20f22aac9930aa924a64c8855485032524140490f928e0a020e8c93103a1241e49781d0920724cc0e8418592520612033c90f00cd012648380489203240402448ed92060122003c8ed000d23ae475800691d323a40034c11805630426b4c0131ad12f9e0178be697c700c45f14cbb810e32ea6d2c0ad1b4923ee2b388fa9adb00ec6b64d5d91a635725d6c5ef175935860448d60996f1c1465b4c9f85da327a369c77d0da535ce45c8e2085871c5c6b940eb805e03aa040c081058506ae03f81aa8183007c06041f9804207e20fdc02103f508a6018822888f300cc23c447b806611ea22cc02308b1115e011845698131c5c604452d810614b205fc01f017d3cf63d08c549e5f0a1c79e4f09919e3d02746c8cf1d1935960158d649aef00dc6bb4c3f90ae30fa247c03b091d035e01380d681b3009c06c40db804e036a16bc08905ad06ee04381ba8383021c0e0403f806a00fa0e1c087038506f604381bc97fb00ec5fe40f5806e03d207cc03701f103de01b80f6846f00e411b4233807208ca07dc03701f5085e0148216837f021c0df4235807208d211cc039047111be015846e842b00a410a421180520842109c0290425083e014820e9aff021c78449c789d6271a6a8c02b1afd301e3d1886c942307f4103826a93cb16f433b854b11e617ec57644c382da19cc20dc05b07910a0e16a8ac3149a0a0c5af841191a63cba141c2d50822210414183e916c22a2c56183e507ce01ec1e5841b16b6215c603879316a6130c41688331aaa349c3e3853713ca2d5a261c41108362d6c1418a1116ba210c420883f15162b0c1f283e700f62934206832f06762c6c5768cff062603140fe8207019e006c02e848108b6130a20dc28307d22d845088b5d15162b0c1f283e700f60f2c6a88f6f0835354614183e916c228445ae8a8b15860f941f3807b0796237420dc41b16ad2846208884105060fa45b08a8b1586) (ReplayFast.packedGroup 6 0xd6a52ac34517010d6e7d88b10843f3eb435c8353043e0d6c5be8b23171a2d9c5b982dd0a963f1c5c48f6b1446346c4988705170e213c4c68a5515e90d6e7d6835b1f732c1c1958b1c86b70d6c7dc4fe391d624627dbcfcd1ed50d6e2a58fb706b53f4e4798afc9f9f1de43954fb78a963edc59586ff07b6333c7e6ca2305c624c27e0c12b17853ede2a582dd06563f4c58a498d8be621aa288c08300fe1b3a1adcb851fc62c8210fc35b0796144410f8b37162e1bfc5978b330a8a263474cc2db1325263637f8b33166a2cc433b8b2f0b7e151431389a1137a167c2d086c70d960b6c2818b2f1666151459a862713e224cc4ca89490ae2182422a8fcd06bb249c4c6852c843f087c7dd8fb706ba3f047f88e990cee2dac1a28b069f6f2df45b3867716e50d764268fc105ba0d747e78b6316ca15147db4fcf9fce19dc7e74fe786562c2a565cacb0026003c00889b0843f087c7f38b89161a0d1459150059382167c801c9e50d8d3f9e5cd8fe7160a2c6c1a28b5c9fcf3f9c7f7cb6b160e0d1458e4fe78a863a647f38aff164e2c7c3c08e4d140227fc5048c571a2a27042cf8fef0b413fc6584834516ed3f9e195832f16213a665858b81068a2c8210fc21f06bb16f474c421f86ba2d645868b7d16462d9c5b9862705ba150c10f8c571322264c2b985710c0e10e405b84d71fcd3fa63828b869fcf2a6452d870d1fbb11640038976843f150c16e862715a22a6452d89a1137a167c2d086c70d96140c0ba8fdd13e224bc4ca85730ae202dc21584dd08b225c44848bc5043e07a412d81d09fbb189c3638a9914b627944ca896f0c12181c0958705086a296c3868fd893cb10d428185730ae202dc26e8fe886bb21341ae8b5716aa2d4c58d854b05ba1bfc499894713ca21aa1aec84d06ba2d8c58e8b650a8a0b747dbc6271fba3edc4ca4fdd8ae602ec6898aee86bb0d747dccb0906562c7a1aec543109a3f547ee8aff1652390c3f486ff06ba266e171899286bb2ad453e8a3f0c4e150c4d089bd13a2167c2d086c70d96140c0ba8fe7132a266c47b896f0c12181c093812b0862135449982e906aa0d7447288e9175e240415f81f31f713f9e53e8a3f0ae615c404780ff02a2114c57380bf0bf6244c4338979178a1de4786847a9fbb189c2a1884d05ba0cac37f893311ee150c2b980bb1a262b927eacb0b06562c82288cfad1fba3f545cd8fbd112e288c5108a271dae346c4e08fe71fe2400c802854b0b3e16847f78b050a222d727f7c991185a189c2b986070ae21b1c3658151011e10c426b80831fdd40165cd8b6b0a222c1a801cb9b171214445864fef80663fbc7ed8aff1feb0b744c94ff197362c242888b769f1b32542a18f8c9fcf2e6c585851117013f767d68b35165e2cfc5218a81166e2c5c5998b310c4e16fc44b8ff10a8a288c62b89911a363b846e686090c0e114c05e80b71fe93f567d68fd516c22d645aa8b531636225c2a58fdc9fab3eb47f38b6716de2d8c58e88970a8a3f545104fe78a863f9c5bd8b73163e3f7444b4fff94463fae37f89309fcf150c7f38a5b15322df45918b8d0c4e16fc16e88971446288476b8d1b126226442b88dcd0b3e10d430384d7016e3faa7f3c5431ffe16fc7f38b209fff150c7ff8b2b15fe2c8451f8a7d156a225c3138a231442289c76b8d1b132227042b88dcd0b3e168430386cb08aa114c0a8808f1fdd3ffe7ff889720030cac58a4fff8a863f767ee8a209f1b189c30385091fad0d6e7c6835b1ffb21344584ffb96523fe61958b129fef25bc4ef8d810f810d6e7d6835b166a2cbc59f8a4315022ae459b8b1716662cc431385450b7e3fc462b89910ae23734304860708a602f405b8ff5128e345451389bb112e224c36581770a1a0a9448ac91502593fd62cf85a11fb605ec4c9812d05be3fce47489249fe32cbc59a85bf166615143138ab9150226844de8a210b3e168436386cb112e224c2818175054a23bc033898f124e3f3430489af1dae15c422a852c9f9b05d404b814902593ee63e6890e86b73eb47dc8b2b16362bfc5908b23147e29f455a8b1f163a189c2a285bf1f9a315c4c885710c12181c22a84530252049c0958fef0b3e251c513889711260f741ad850d175e264c38188e49fdf32f47ed899305d223a47ec89011fdb1df43e68a349fb71bf43818fd89f730b747d68fb916c22d645a98b550a963f4e7ed8fcc9f730b747d68fd314b62a645688b7d171a2d9c5b986270a9616fc7e68c571322264c2b88dcd0c12181c21780bb016e04a426b8fb90b3e3fae2848fe988b225c44bc8bc50e1211ea7dcc9471a2a289c4dd889707ba0f4c7dc4fd385ba3eb47e7854506562c547e689930dfa3f4c5874fe78b7a0b742df8b8510d6213c5bf86fd1ed63f964c98a209fc73f747e64fe197e2113427c84f7110d3f5e38187010dfa00cc6e680b71fad3f7e0d588ed12593f7616e8fdb8dfe264a7ecc0330a123f5e23d800712f93f5616e89930dfa2da47e9c84f1fa31e544344fcf86562c227e6ca211ed53f2e31c8fc988aa15c27c6cf8d11661fa47d88b5d16222e245bb8b3b164e151416e88b110a62e3c37e877d18e53f1e1a28b0c9f8b1c144c94fc38dfa264a7e0cb211f7f2c7c33b8b1c9f772d5c5aa867716a53e365cd8fad1f622d745318b8116222a845c48b7716762dac59386270a8a)))) (q (q (ReplayFast.packedGroup 6 0x2bfc5908fb107b60b8c5738b270c76333c44a8897163a19d42af88510bce16d443780df215228544ac9071064d42a643d887707260e5485450ad956e003c009801113e942a659086850d0e2ad453e8a3f215142ae77085a10d961394476892d02ea06aa854c7f32149429e3e48b22a14b2ebc3e78bc699eb33d480050a38b8a2dba67accf5043e0cac8514f4b8c763d2a851cb0b161242861ed909aa13f11ac6af509d82ce047284dc62b0cf639cc815c6eb112d33d667a90009fcf05ec04b812e99eb33d47f34f998c8e23b44d94cf599ea0b7410f839107b60cac582902b112e288c510895518fa257c739836106be189408f82531f622c447cc9095865a2b927ccc5590be621ac2c48585107e210c42788511f3202cc0638d7d0c42277484a8306a13300444ee502b8d0240ac5835097920224e46e881faa12b147c0f386c103ca01d411b5093802227e2848c52d0d9d423e5d58878811f023c2a785a0a11b1e746af508b85a620d2844c7f11211421e2ec85f315dd42162358746a10711ac2c541e983d22f0a840c54f012e168267accf5200141fe0bb86caa0fb1e843a14cf5843e0f6c67a8fe6a0f724846d5507986be1ecc44a4cf58c7639cc5078c4d199e0d6c83c85bd065633d458350798c7639cc5078c4d112e1a14343889507220b744ae835f05420d8450a89551dae17fc644907506562ac453c8067175e249c09780bd060e15cc0e3906aa0ef02f418350758a9202dc2b9507397ca24ba652c693194941763498d1d19d13fe6342905c88a324242288bae843f087c7fc8b2915fe405c55b8a411ab941c61118795164941be44588890fca2f3a836c791199511466d5845111c91c06381870111c94126340904c9ff341247fc506b8a8e1524472506991d205ec492812ea093412410f4c918bf63242833c54316dd41964f889c50e5532b62f28caca0c71fac5c75061823e1872228c54708a215c282fc5e50b69417628386c6a0930cac824505b8bf62bd282cc04912ee116282bc5e3198541566268f72a0a7294451c8e4f90a2393a828c5470e1624c2827c51d0886132a826c5430b41412e2a18930a093403c51e8ab31ab9411e0c68422a08b004c0078038a0871f0426d87c4a0830244097503f88d6163281ec70f20771e1c3a04ef19116221c778861ca063147c4e3502da0720d82779c6531116221c14b8559132e3bcc816816900ba2fc431080a11ef940b62ac8653050317bc2c4421f843e40b41408b2b1fe22c6c5908b1f14aa40dc5914a5585c619ec7b585451ffd0a061408b0b14aa0a045859031043d40e64b38a28a06321441a1886b0bce2bca140c21f05022c548188345172d40c658a88510686393c57e4281a05a087c818834505010e3631e8639178d0afe0e9823285030a047b5867b16ee214433d83431c9e2bc2140ca211322288c16e8cf716ba298c5508ad916ee1514313867b126218243038127025604a421c8a21132228a46c0870d097212f43da88e5178a36ac5d7838d03e20afc140503790a2178c64850358a8e15245e250338bc621aa818cb090cf62c143138545206136562e68d94a06329e451d8ab105ba3dac5118a211262257c4c890270e1a36043048607024e04ac09484b9097a23a4480890d071a0f741af502d843e40b450e8ff0a05f154c474502d843e0cac815cfb1143a2c42814cad5153a2f22813c70b204b15444c95023844208745d850218a561b1a80fc35b1fe140367548c3f1996149c0cb86bea00b1d0c39f8295041d400e3ec882a92e325e44b84fc78aa615440948bb0858325fc6d5421f9f5a087c38d8fc705822d7c5bc8b8316522a945338b6d1732189c16e8fef9ed6246e2df85431446289c76b8d1b200a24c2160c2c11f7a0b047f782c112363fc657f8339164d246e7d682c117363fc448d8a551615246e16e871b1ed6152c5118a271dae346c49889c10b3e00cc8018345160a28ec48d500380662d74531891b8c4e400a160cfad05822e145b78b6116f62cac2df86270a860b743d0891b0e0a26644c989f108e226844de89950b421b1c36585730ae214ac07f844f095617ec57e491ba0222e4a487c961135e36041af42c19f5a246c5a98b07149e2b145468b63163a2d942a282dd0c4e1e8461b8b69109e219c2de8f6b144628845128a271dae24c44c889c10ae615c4385870d1b02181c30486cb017a02ec05b844f11d62f1425c87b50252357c4968dab03ce06ac1c682c1121d246e38d8fad0f42403458d8b21163e150c2df86271ed6288c5108a271dae346c4c889c10ae615c42cf85a10c0e1824365808f085612e409380ff08b202fc48d8976a01b3eb416e900d0b7a330c80f85430b7e30dc5bf501f96aa2d6c80ec54b186d403616e8fad203a152c8068c3720222dfa80ec2dd16aa150c61b901116e9403616e8fad0a9630dc7d6900d128e289c7b5500d8e364034427870f0a96167c23890090ee60adc119870f03a6406e3ec8740a01b152c52f8f6b1a3a00cc16e8b5b0c4e40347b550198c4e15ca806ca23144e3b5c49889c120053f1e10f900d1f8d405e1988b18a02b0cac581501386562c1a808c84f10d1403e1948b02989f313c7b54c378e0a1fac61b500d8f42402e2f78870a0131c3c3c4884f0ed93f1e7e38b29172a401e1a28b129f8f0d6c5938fb314822adc641435b8656) (q (ReplayFast.packedGroup 6 0x65c3828a51152626c4089854b14de27ca029d16b14820bb454182f700a6014446588d9078945c62ef9102a2df40d449a81f8a2db1db4819c7730ffa08ca17bc2f7108640ca6b6c84310921a8c6b6516b85ee178c421800d00160024435832911b228128b4c8d719390bde8b482f71086014c028916b14820bb454183c511b632728b5c2f710860cb451c85f911ae21aa8b4c2f71086233464e51678d163482712c11d023206240df42f78012002c00682f713fa210c71251658b7e06a469b8d96a2c72684479507d8ffe01ea17bc2f71092014402a88730ce617bc7054f8d87d2230c458436988aa114c5e142f794b20024005800d06d227f417b8a4914a221244cb8a4d0c76150c16c8f8d142a24c483e86ff14b941f6423802b005241f27c6c00d0016002464989c305da36244fa42f791b229444248997149a0024005800d06d227f452c863b0a86210c16c82f7070621a4006800b00121e843ca8a5d13de1bf443d8e4393e2283a17bc63b14a2210c0138025001a002c0048a8313ea0bdc7218a6d07d222c445786751c56149c70c8a390226107c0d682ad00f5390e52886810c76386451c88431a250da61b488cf1c86222a1b4c36914da2944006800b0012458c7c689f4a2c729644248997149a16fc3408a49066628e40288027004a0034005800905da3dcc5118a271a36270482680df022606748b286cb0c4e26c27c6c36914da294452c8849132e293416c8a49066628e4028800d001600247c689b122ca458c4248e2b01f6063c30e5165909206fc0c3915d0c393f5e2818fd69f1b1a042df8543145a00743138d231236288c5108ed71a3624c44c88f8d0b3d2aae28f862086d322dc445884300a2003400580091c8629245558369116238ac8ae9163066627ca8b1c027004a304e2fd81149557390c4218051001a002c0048c13155627ca8b0c19107e5390e005800907720ea417b4aab95562a0c1dc83331491304e45b886b004e00940048c131c86179c715915f822645760c681be9c87390c45882b907e606540c58112a2b71a047b94e898baa43da0fbc1f71d1145660698312a2af016402b87e6a2ab168c7578758a2a71e9c25a5151888a145c247514f88ea11dc5d8514d877e0f0402e4c179112221c1df83c1182d218e44488870e8205b4431514b8a8a189c6ca5149942a21e28a3c53f0965451621d848ea28705841bf51418b86365a89fcb51079a2cfa89ec37b05120e0214ecb5106622c520e5c29d039609827aece6906fe0ac47ae513b84161d02893c6fb108a449c394513989ae115a87cd0f90e5144de5678011001e27ea381c70305be24c21cec39d0faa21e26b6cd6d0b6144d642a86b5100622d2899c18f01e9325e2c4858b02da325a607cf9d181d44c601e84b0a25f119c872512d8022004c01b512b83720472894c68f19d1351629b8d44a24f113c2c251258f2220aa891c46d1d0944863458b66a23f14fc37c511d8a7a1be288dc2d3084544662a28608a22f0b4c41851158b8241320e4c1c903f5444e0a78f98a0f325845119078a22317dc57c510f941e25bc303510d92ce286a885c8f7126544260dc86f2a20f150c58251058f7a27c2881c8db10d543fe87f8baea20315643248588937326e434b50ff8e0227c287ec663111543ee38688e8a1f32f5c4974c8d8fc6323287ad0f5010e022c05586f8a1ef155c2c450f5810e022c37b50f3806600bc2d150c98092263a83bc2dd071e41da80bc62f0ae13fc62f486490ab22e825dac5dd1769087e10f835b16562c8480b8ff121e619d433d8681163e2c74428855f11b22c641e990c90bc622542d8848721d543ce46c8b1907a62c8486488969d63213c75850c991b22c645108c7d192618ac58f863b16361564312838b2192374459150f18c8243be1ca887a9d77346c76b8ebb209939663638e5910ed43b61c98878a02f0d6c10f8b291fe2233c80b8afe9fe30d6c7f850eb8fd62c92874c5450ae1439e0d381570d9543962ab85d70b09438e2ac86530b11403e2fd8d2486b70cac1ad821f11b2403a870c7a10e81437e2ab85591f5943762a6859ea1b739cc72c86c6a1b3046408d8163037d435e2a1859ea1ab17ec75850d38bc62ed2868c6fd1261433e1e9889694e7213c53950cda0621882865cf7d0c4143262f78ba0a16f42dc30d50c78fd62c3a862c545186d430e2a18c36a0371e1c387901aa17b18b485e50c18dfe2e2261ecc3d0ea942fe3858992a17b049c3044a1d8e1e287285dc7eb172142e60c980b0a16f064c310492d8356019c49650b5938e1882859c15d0142035a857c223171d33d60ae80a10282298621e84eb14c132b60a08a6180ee132a50ec78b19950d5642b8cac843f33d410f8b2b06aa2c6c57f8a61143a288c719833715ce17cc85750b1872621e413c835ea15f21ac438884f0ef23b2459250ab8fea3c32854c3df07ba2eba50eccf5043e2cac530835516362c8450e8f6aa0e31f5451a4a1d8d02287458e4a6199ea3fc2437c89707ba0f7c43d88770d8e3fe41c984e117910d5659083530c7621bc58f867b0a8a41c45118a2118fa2644530887b0c12181c1aa87b5126141c658f8b210cf63daa437caff066e3ec45938b210c762ad451f8aff15ce0cc44378a231442289c76b8d1b18fa270443d887707260e547278b1d0d0216fc2a190aa90df) (ReplayFast.packedGroup 6 0x2483743bb80120eea822c009208901c600480709e5f0024797406f801201ba01bc009006d01ce00480728073002401c4f8780123e1a01dc009007529fe0048a7e9f4f00247d34cbb801232ea208c00908213bae0048eea99db00246764ee980123ba276fc0091dbd35ee0048d7a9ad700246b54cdd80123372641c0091905356e0048d5a943f002450f499d801226726aec0091ab92f3e0048bce97eb00245fa4c0b8012302a02ec00900b947160b6816106f9470e3458892a38317c406b4e0b9c16217a8dfc009108621242ec8f86a37b057c0a051bb8e0a24c28dcc65d236f234444351b5867227728d9c20b063146c60b18422a35f059c0de51ad82c2050a8d5c9ad11a60ee48d582d505a622240048cdd0fb235a40b5888aa357002446983b91976109a8d4c16b0625469e42b8776a34b1a0436351a19176221a51acc15146a46828d1c1f3234307ac5e1519f8bea00328cec7a910e1466e3ea839910f1466640686f4a32f23347b451958a9619dc2cf4f598a563d621e8c12907a206128c9c691112d46463498ce8a31f06c4212518d8842209420e51878a96461a8c5c471231314ac25751878d1616828c2c5371055460e1ec8bc8a3031a2c44b517f917222c28becc7d1ba145ee2a586770b4145e631d8ddaa257233c43441798a86168a0bbc17702f2225a84dc5210995414e45a8811116140ae17385491325141636885050a593b3e1d783169c1f114c2b849698b8623ca004c00912d137de318887a949315143188572801300241948a489b2f288c6914d2b989a348a656c3ef06f12a0e31d8e7294db1e4c3b747558a1e1d520f8c6310d1640ac6c441e983e207a2532c18901f529663cb886c9483114c4744a398a8a170c6cb868b1bed00a64d08d1b18fa2644511887b07061af200ec83f10cd002600e8a65001228e4012c5fb001b2364005c7a710e100260058009001a00a40128cff1d9d0c3e46d80278bea21c200ec025003a009c014832f14820e8c1874a4589c621da51ece0f0b45265e2ac858c8d7b19ec44b86090796047c1bd4025804a1af4006800b001227e44fe8cad14991af6004800b001a00944fe8cad13ea233c196832b14723cfc51e40258d7a25a40138025065a0cbc51c8a650bf244aa35ecd2b14da29141ed800d0016002452c86bd13ea426c4d889971ce6283c6268ccf1506299419688d920a5265e006800b001218ec4cb8559141545de2869173885a1302695cd2b0016002400686bd22e627d28bac841115945ce197832b14ca28f48b5c84d18c134ae0058009001a230c695507f8d0641fa882c0e90b4125a635e8a40874323b44b483a0a0fb1acc30d50418be20452767c32d13e91af600e86bc9c1727c44ff49b5936a27d2695ca8313f132b600e802700520ee418b4a83803a0cbc35e8a4094bb0e8c1bc4a5187be2f32519c5c11b99137e26e84df1bb51b7e11782c905751a5e42183e91192014e34e88b0805734ac50a401d801a002c004801d005627f446986de805700740158a5911ba1b7a015c87314a20074006800b0012014c4fc86c511be00ac519869710bd28ce5198a0118fa21ec1c18a5d148a0e445418a4094bb0034005800900a627e41768a4d865e27d2015c00d0016002402989f9109200ac01385bd0b962932528c00d0016002402989f9003a231c83e4a4d8b16282a519c849132f003400580090c4a18ec4cb8a0a945b1fe483642f7989a218202acc7d10ee315c4c9871d0ae10076006800b0012014c4fc82f7003a27d41a28a3d0f56009401480548d2f0034005800900a627e4423802500521de47678a5d0f021a5a4dac32f13f10bde006800b0012014c4fc801d13ea0d04524407b8332064c1be40518d4e2faa00ec6df05ee01ec536801d001a002c004805313f22a0c1c182ed148a21240128029077227f45268a0100a2282c70585bd10be0ce43bc8697947a015616a825080a30034005800900a627e403d8a6d05ee0bb45228a83077227f41c1801d149a28846558f6b112a0b645198a2d00a201542b48a510c4a19c4339887b0bfe1b1450a8a0f1dae257477a835f02fe0a845d78067124626d434b85c11b9a052c8204a51801a002c004807b14da0bdc1768a4515060ee44fe8383003a2934510889505b22124528887b141e257477a835f023e18744d885452209294617b807b14da0034005800905da2a0c1dc89fd003a212402880550c6226c430e8cad0c352936006800b0012212463e895f10f63bd4312811f132e18745268631136100761768a45001a002c004805313f22a0c1c182d9109228cc00e86750dbe0ee44fe8f6b1446288468d8c7d12be42c443d88791dea18940a784e7132e36ac52689210c7618c452c89b11fce1a6488a8a508dbf0034005800900a641f44fc407b801a002c004805313f2210c36f916b0d6a1adc03d8801115e0fac83e516b801a002c004805313f2210c8b546df801a002c004805313f2210c36f916b916222b440087ff00f60fb483ec33514911b7e541884300a2009c01280091c5645ac8b98a390232044c36f915d081622bc400907ca2e70034005800900a60cec4fc516b801a002c004805313f2009c012818d02260cec4f942f785da2914006800b0012014c4fc8843004e00941e583db14da22bc45887f910021ffc33a89ef00f61aa435b86b3031a))) (q (q (ReplayFast.packedGroup 6 0x32925edc56717b5370e10283169b0f113c39f4d359446288476b8c7d0ae233c643b844f19e133ae03e861d10960bb475f4c25871621e25e9caaf068e0d3c55b8ab304163752470d0f511c23a0c56d48e18bea43d239ac315013e3b7a0d0c1a10d95111e4698cea80fb111c56d807d184a2b7a373cadb0be2388a2fec85f17d21cb2055d0e5091d01f62238adb01160214036807d0c4a2fe42c886dd0bfa23845618bd30e22123c0558a151dae32cc6ed8d8710bd02ae5e987130e2226b403e80ab0dce2114027806d0996188c05088fb1576012c43985fd11c219cc31288470116022443d88771ce6324c1c187c7156e2afc18b88dd0e6a20d25e9c07d0bfa2b5c2238adb0dba18944518ad28bfb1c3c2fe48e180fa2fe42c8806d15ae23845698711091e022c042846b0f3a12ba470c44715b601f436e862511473aac6f64763827e0dfa36ec6e717f217142e08eca80fb111c56d808b010e01f436e86f1159e1d8c2e285cb1b862b1a3b1c6dd088e2b6c43988e115862f4c5698d350ef62b5c45187629a6b111c56d8d3d108a1b744708ac30b0a2f4c569844f0df63dd25e9c845174123865e980b30dba01f42238adb108a20fc035806900da013c470870f0e221c4c56b89ad0996027c30d85b51596480469a8a4891c3111c56d807d010e022c36e86f1159e18ec02785691d2a2b4c70988e097a701f4043808b0dba1bc4567844715b6211c42286fb009e1624561863b17a62abc1a3834f156e2acc18983150706079c1058ad31d2a384c43d8a151d8e36a63e4872a97a7021c36e808502391b7636e8713088e2b6c3878a3181120214035823906720cbc5598ec1156d1d9610587a504a11b7643986dd15a616f42238adb0df6219439bc7c911e91b76569844715b6022c04480850ef21dec3c08ad71566228c4178765049d01f62238adb10e61bec034806d009e01f451885bd0e6e2b4c70888a310ca1f2447a8da90f021b7455986c10bae3a545e94e11888e2b6c03e8ae3146216f439b8ad30cea2b5c6cdceb51bd91cde2238adb15c619d4045808900d601b43878d9b100e224c5118cb310be1de439b882e9b371c3c75b4a3180fa022c044806b00da28c4569870f0f3a1cdc9054a3194622b3c2238adb10e60134027871b0f921f9c3b18e11224e2b0c726863b1b3538462238adb1c222b1c5eb8a071c9a370e7338ac294633ab487a4763888e2b6c0458089010a1de43bd882f09661d8c56b407d90e60134027807d11461f9c39bc08b010a1c443ce8737095e12d42d48f8091470134027870f0fcd01f66e188a3108a1e7403e920d1c8d01f66e188a30f222b5c3d58ab30f3a2b4c3bc884514622b3c03e8e47958637be2c28f790b1928c62238adb1bde391a03ec44715b619d437d807d00d601a4518806d0b9639345008a0713fe282465e8c5717ca34544e090710d8e1b2c9088acb0d5a2b1c2a18dcd09be30ec0a8c151219343242965211888e2b6c2e58e4d141227043638a01132231f4659807d1462151443b815312a2181c2728bc70a02483e4c4852ca41b01ac034806d0c7618c4567869d1595370e6e186a3159e01a4035806d0d5a2b2c315844f11461de43998ad30f9227247bb4dc3889e111c56d86fb158e370c56988a30ef21e442528ad71c8e2b3c2e28ded140232f47ba4e47918a43d26e1c7331147022c044882f114620d2223c08b010a01b4906844715a61c3c38885e30f42123c25787371b8538b631888769b87022c044806b00da20bc41a88bf100d111e90685ef1b861c6c906808b010a013c74a85e30f4e111a6e1c71b241a022c042804f0f1e370c2f78763241d370e0458089009a013c7238dc2888f38b422384aea41f3a54257520d907e3b32905c807105d48260d48e7c9d2b11042374d99827e1882517c089010e3662471ce49158e3a545698a2f11c5481e2a58fe523014816043808500d2480a74dc78b1d351dd641f87749c23164470852038236047404f80faa4031d24045808500da1de48a24e0d80d601a4036804f1586150c2cf8e0d089e11bc6a88571087e189c30d8acaa3ff034c2c451458966451425a51fd87aa226a8fdc2d5105947e61d78f28a3ef3b2459f51ef862a0c440b491eea3eb0bb418891f387560eb402e51f185de1c4c18a83110e821d0c0b484f923df0a5c02e51ed90860dec1c0816d051201728f5c03f095d479e2ab91e6a3d31c4c3a251e78bb21612817c4fb02da0172380c551205d019e4c886072232225c286817d0122052c1528067121a2ebc49388e90e0204b417489929cdf19ec72685cb140227fc5048e6f12a2264462689c108aa446444b8ff90d8e05f41528bbe8cc7478c3318ee919ba47961d88888922b183c303817d029e24528f1c88b110e0ecc66e473d8b1a1cf418b51e18a7e17a437751df8f2608bc3b751dd8d6e476e1f688b0a3b30fac45751d79186322a8b8c85122e1475646982d51069474e4b389e6a37f0bbc17891bea3a314fc46e86f88e63008c0108730a39f40ac17288e8955715645558d7ca39b16fc05e91c919e637328e5caaf0022004c00789f2a393069c31e86caa2a312d48a884b0a38f0c540528edea1bb113c2c680dd0b09305e21590dc8013002460b4c0f8012303a8a6c009229944b6004912c991b002464648638012218a64bc009192d3bc60048ef0a0df) (ReplayFast.packedGroup 6 0x1de425a87430bca0c345e94c29809a2b4c18a820b1bc5304e5598abf1cda2afc571cd9f1bf12ace6d1806d00d601a485686e7065a30a455749d58226275425747518dce2b0c4708dea8bcf1d446f8404b80d601a4036804b15b621943738ac311c22b3c2e5863b009a2b4c044808510ee2854659885f06721de47258ab2809701ac034806d0096028c05482f1215a3b5404380851825012e0268ad30f42012c4708acf0dce2b0c31d82ed10ee283c6268843186a2afc1998aaf10d2358445f85e715c6456c563404b9bde2acc0258aaf00da01ac03483432159012e373804b188d37be373806b00d201b46cf90ad065a2abc0258d9f188f036c043808500d2391c62381129b6b11942c646e7809a2b4c3738dee9b3f013456987a3011202147254a318d0a33a2373c6e71b3e01345698db503fe28c26dacdb51b3d39e606983149ce3189443b4e6b872221e2733c20b06211b9e0268ad31d4a1b9c74d4e2990a6212a6f7cea515b5367e6cf8adb1bc70ce45594dad8f161dba6d3c1dd0465367e0268ea515a535ce427886c9ac3399c436425591b221c2055cbd7142e362a026c255009a2b8c45f804d15c6095442680ab1a262aba623c5e701f530a62fd8e46982b07541084bf9875e223256bc5f10b11161e2f8858684ab01345718e7115b6013457182550ef235cc6b0425595b602ac5578089010e095456f87c91b3e1b747148427070600ae01588788dbb238456785bd0b96171436e8ac3158e034c87b4a2f81a60c5a471c55f188d095612a8ada9147005406d457f8be2034c77d4255809a2b8c614804d15c61c6c12a88e1159e01f4035806900da15fc2e585c515862b1c42a85571bde212c6f18865865e42b22bfc6ff0e360954045808510be28045038cbd17ca221c3e387290e56113c43284ad096a11c43d58dad0eb102ae471857f15be1f244708acf1b4e2b5c0558bd7140e1cdc56d8a17009a2b8c035806900da2fe41c188770c56228c5658c15215a0e5c1c88a2f157d30564268c9b066633ac73c8abe97f315fc56f87c9211e02aa471c0ab17ae281c6d38ad7009a2b8c4708acf0e6e2b6c4618ed091472384567806b00d201b431d862b1eea2b0a39bc5d11bd902ae6d38ad70dfa013457188e1159e238c56f80ab114622fc56d85d10ef61cda451cadf0f923f3c6b040ab91c62b7c43280ab0f92369c56b88e1159e18945fc8c9b0b8e2b6c3bd8e868157238c56f87c91146369c56b86fd0e36022c042806d1bde30546b0877901561ca260ac8e315be1f246d38ad70dfa013457188e1159e22fc56d85d10ef6217c3948a0121ba39aa471c8a31b4e013457188b90e36095444387c715ae238c43285ef15b61dec60a48e391c6013457188b90e36095444387c715ae1bf404580851dc612d47498adb089e3a8439448e38e3609540268ae31bde22e444387c715ae1bf4045808500da1de460a872910ca02ae22780ab0959228e451857f8afe013457188e323af1e9c77148a3809a2b8c56f88a3117e1e9c6b0c71b1ac1228e56188e1159e18ec2e68da715ae228c56d4abb8f5a12d2517ca2f157543764708acf00d601a403686250c7618ac5618acb0ab2437273ac48f095d37be2ad845d1bdd369e0268ae306660cdc19d8abf1566475c56d4d8d932626826a1c8530ff2350a5d6c7eb1771111e3fb889505464122026c06d00d601a402690ad175a369a026cbad15b6021c042804d15860cec73a8aae809b111c56f88e1159e18ec0268d8d144101365d68adb11c22b3c2e5844715be18ec0268abf0112021c90683a3083a2eb456d88e1159e01f41e58895199e1fa456392051b1548362238adf11c22b3c5d68adb1576172c31d804d157e224403e8089010e01ac0348bb919620ff43f48ac7083a0e0c43d9205942a32cc6f6906d15ad111e0268abf0e3609542234e1d8112021c0358069084a38742134db7802e035a5d6cdb71586013455f92051759482e71b889a975b236467b8baca40b36dc5398ac29cab213c3ca912a9b6f013455f8e5515be233c0448087084e0ea43d38db6a403150c4f84e559caa013455f88e1159e18ec46c8089010e109421383cb0706398e73188949cab013455f808b01121fa446c8e54a24f1a042a1863b0b3e3d0c43b50f58dfe23d2824c6fd0ead3de633d88929eeb15645654ecb8b7e4122760c7c90dfe37443958e658706079c188404d809a37e271fc3d50dfa1df411189d30ead03765128894809f288c68d904c809b1c6c0458089009a013c06e87e9066a2b6c3d48833105e232c3f349ad8ace15944d64e0d8c561bb455b4dfd84a2093c0e98214956f19ec69040dd9cda0f5444a87a9011202140358a231bfa39941948ab704a2093c0fe82391c7e2b1c70680dd158539964708acf00d601a403686750d0219ec5638acb1cca0ca48564e658abe326c6754e0d9cca0ccc55740dd9a361ea44708acf010e02142a185bf11e6168455780df10da03740894dfd9a363b5c64d88910e362384567806900da21444278ac70d821a045d68ac30a8616fc4798dfd1c193afe68d8d969d6f26ec3674ead8bde31c2470cead11c13ad644b818183021682755c54312a13a9e1cd8e838c8a21ea733c8512409391e04380850096047408d809f01b5388e02a84589c270f2c7534e118bea21b26eac0e30d2a1682652cd15189a)) (q (ReplayFast.packedGroup 6 0x12c8fa51eb809647aa331c04b0cc5478e02591e2a3e3012c8f84009809600228a6c04b229932360258c8c9adb012c6b648638096218a64bc04b192d3bc60258ef0a0df012c8374ef380963bca1ddc04b077500460258010801f012c00740138096004a208c04b08213bae0258eea99db012c6764ee980963ba24cfc04b133d35ee0258d7a9ad7012c6b54cdd80963372641c04b1905356e0258d5a943f012c50f499d809626726aec04b1ab92f3e0258bce9823012c6084bf580962fd2605c04b181500fe025803e97fb012c5fe405d80960172945c27f074146b61bf8379032246b2944c5470a922f8a943c7910ff64a16242866ca507012c034800f0026004401d866ca5031bf43bd8728a4ff012c32a865100b949f62ab85db0b1549ee424855b0aba0c540fe8036a4f3170442f527781a6303a93ac901024224326d4c6ff1b5149ce1498214a4e323147ad526f8e221c4c4fc526d80964534444926b852a0c5a849c04b0026424a6d9c04b0d621acc6d952698096082c89d874309f247ba933c83f1082490a932c8d719ed47ce02591f2981f012c8ac8315181e498e149926182da0f1292fc297052a0c6292ec0cf1ad1439e7268a09138227fc6268a0118fa1a042e2863b1be23d5c36583471ff2225c0bb82a51259432636390e72191496e31d8d8aa4b316c42dd85e501e946664059198a133012c0099098a4af0cd45a552558a42157c31188e30c36494e0b08f74a4a3027c07a4f6183323d82927c843108e1dcc71082b70465493600b801508de016c10a524b8096196c32f805ca493352448052479136464671b90489387012c008800f0026270a26fca23137e1a046f8863b1ea646443fb86c702a621ec43b8baf09be09fc5e3524580961f6477c8862a487012c2358ba10e7e1d0c55384fb052a017252cc84f14b139ee4268e7aa48323648ce50b9908e21140cb90b8a47f0064135523d8f3230ca91dc805116939be3bd86270a8a39ba7bac18f1ee948e6379881d0de148de0838163037531e61e58c78a46b1dec5925233890616c2918c7ab1bdd48be19d8ae69a3f150c68f4fe39fc602fa916c03d095d48ae0dc86f6a45335244c95227973e2c9a912c7ff1159488e1638830a4430fb41f590aca43f0f6c44e40f381e601ba90ec63b0d0216fc2a18a231442289c76b8d1b18fa27046ed8dcd0b3e21dc43d91a508aa055423b87d521913966419882d0a561f1c72c521b94422ee290cc3db05c60c9a90bc0ed00dd485643b92138dd63482908c4d50a59483604d812ca40b094c3e042f785ee283a8efce090dd630928e7c22d0499468e3f48e5ea2b70f6c8a7c9931442227272fce5f1b1544e6291806aa2670a4c1bc4feb9fd62852896cc2522471bac86750f78fd638fa86ec5f521ab235c43850718f4e17d4255504585c63f62814c2e3162d408e2df86770d8d3f6e2a18fd99c8621da7e7cb3703ea2c027d3c6230c3605840a04f8f80ae19ca7bac0a70281391e02588b11c8e22b27a5cb191dbb0ccc5734ed58096003c8964ed1964a3aee1948b4a89373d2c5ab863116e1125e24b849b09f93a9627684ca9d433544311861b02c23a6e27b86729a6f17340d48d371b293a4e0b483c89d1b0ca45a74e8780960044009800f13f93a062478e6d896212cc278846e9c970aac1274e47832a2ff270ec44f096137ee5a1833d160d37e601e82509bdf00f41274de3856e01a26b0c33f15dd01a6025806893cb20dc4f24acf87fe456a1adc2f906b507de3e681f68eeb20fc56747718096057402e466d8eea1dc2334c66900b219b26a4c839239d331601091a2993700cc8a74c478b863aea1adc89106b52b8e0189022925b01fc4964adf94be40a256dc7db224510c62188fd8887310e47ed4ad38e0a37ea567c8451f4d2b1e3be907095871ff48ef4abf909e435253fc7171f1d238621691388ecb029c89946e7889e12aa28bc4b10a2e12d236ec04b0022003c00989ee81170cf45824085809600440078013140901b66a4804b001e004c0088a7e80d7012c662406980224112026cb5f17323b2c5b6404b80da01ac034804b215a3b540268ad3010a2b6c3d085fb1ac102261d4888a810b01b403580690096219203ec67f0b3d012e0258adb1bc601345698089010a1d92025c04d15a62384567807d19361e8479e8ac715c62afc7468adf0096311c3e389950e82345410286e7009a2b4c7528ac31e7a2b1c2a187a10dba022c042859f08e212cc2fd8e808dcf1a0476e86e69bd71dfc7644dc985c63f126d1c7050eb1367e31d8ee0988f012c3e3804d15a601f439f8c4708d62b0a557c7eb11351b760268ad311c22b3c36e8adb1d4a2b0c2df8f3d158d1b764708acf0ba21b745574ceb8ff22872623c04d15a62384567807d009618ec3e38d871dc130a600a82051dbd304e179884a97a7068c6e44ab3998e46924eac67b0c561b1a4d6c1d30ee51b9e4708acf00d601a403686750cee2b2c4d68cea810f005406b404b80962b1c5598adb11c22b3c3738ac30b7e150c31d808b010e021443b8a151dae346c6598ee10ae6217c22780b306761de44ea8aae9567304c559804d15a623643a8884d1c39012e0268ad300963cf456d47518f3630d2025cab300961b9c56188e1159e18ec0268ad300fa022c04285cb0ea2285476b8cb3185202cc2bc844f10be) (ReplayFast.packedGroup 6 0x4d1a3b0c7a70f560374555836d111a4b0428f8779089e439c355869b21461464293813706ea0bcc1e5876103ce4d5c9b291591f611d862ac844f0ef21d842338dd700b91d8638b8760a6cb3e6c9abcb89172a2dac5c08da919ce333a960c0dd15560db444690e7026e0dd42ac83cb089e1de430d84c50a3a148428a805d094a1e443d593570dde2374960820126c73ef47d9935ca6af0174179844f26ae375a9b0c07900ee0fea6ebc88d05e60f2c9b082d310b2375c14c536191be20c414690a326ba47d47d9535d97122e3c5ca8c3126b7339c7bb50a3972e2e64851885f17d23dea9abcfe900f201dc00a83cb246616cc2c4883f01ea08dc06981e51f7a079c7d88b89171e1cb46738c30a6ab4d4c44a44019fd210049a985fd20c54d4e3f58b86a1cf2aac09b855900ee0064358935f098a147428a84a5094e3a5c8739327918a1bba873c05d07d206fc2c49203216608048fa40dd8f4e1e7406e436b90be2e3a06ec2f300f20064227877908de354402d84f10f221eac9ab88450abe4d7c06e869b0a4e18641b5821703aa2fe41bf83a321cd0dae33a807907960dac446935326a90dae179836b268d4a769ad8b2a81bb00646a8935f0ef2113c23784f10f221eac9ab855f108a3fa425283cb253a187c99383750fd220443778b9b01ba079c9ae8401912a288c7638cb30e5a217c5c440dd9fd20bcc1e5935303ca08647de80dd17ca1d5c2008b90a6bf1ac43ff9326a6af188430d836d0cea1aac34d86b126ad4d765cb85fd17194d6e5cb8b15171a4d660fa85fca6af0bcc1e5888d26aa21646eb9352a6ab2e6c7fd8fbd112e288c7638cb310be3ddc5c450e785ae237c4184401953a2dfc5c78b5b164a2da420090e6a6a701e403b8cff07f54d465cc8b6d0d022e0a99dd33b16cd4d3e5bf868116d14d3658a832b16554d2e38b8c049fd31bfc7f45349970a2d842df8b6ea68f08dc0f25345a68a2dba3b0c2f3109618843b0837503c94d165c28d9f16c14d0e31d8950a00f401c594534196d61a045c0533f859e0a62851cb8521462e5a696cd2d112d4cf644b8ce70e514cee3408b7ca673216442553378c762df299ac6ff0bf94cce06c8318a6634cc49998aed0b8e2d5a999c5bf0b862bca998cb6516a61734577529da65e131494e532f8c3e0db4446532d865a2be2995cbb710ee2d04994c63b168d33364298ccca64f186c2ac846f09e21254294532590ae16da991c2b507f5063e0c780a701f54c8646e922aa63f1e7467150fd8b9617045c2869916dd287e46a90fd143d4c7611087ef0ead4bae00892eaa23b237488e531b85aa1e4c1275319877e1f844444ecf85da3b3a85ac559155642d298bc45b095e13a4226531580ba4af496451cf83fa473a989c4f72579353629f8d4ca62314fc37a530f8f3e49a2986c54b0cee17142cf52fd8bd24bf2985c84b05de0bc401d5309908e0c52983c5db23fd4c162ed927d01a6162427b8eeb229a4c0e1038318a4fb034c93e4fc1824e3f02980c7910cd94bfe45c92b6a53f1c3c94f52fd8e1e1e2c92152fb872239ac97cd10d06c13106620888b077a323297bc45d0b0948ce2eb9232a5eb162c55380d6a50b1e6494252f38f320922123c2c9048d4a16401928494db1fe453652f1891600ea977cf9508454bb61558830a5d7003c00989f6a5d3149c0cc82b900214b9e3fd87fd1da94b96419882b05220b5a49cc93912014b8e3fc88c7116548169028378a5c3004c00780110035418664983610c4a418296fc03f09654b7602e846d0b094b6e38b8715006d4b6676f80d900ae084296bcc7d1e614b562f6924b0b114b4e1028314a5a331fc64952cf890616ca966c2cb105d332666486cca5970bc417789f6a113150c4cc4a3d8fe64222442c5c10a8628f493c4405910a1012964c0cf062516e61d78bf9080b0c4c0678cdc8803171431d8405080221ea201c403199d10063408401080e39f466744058c761a045078a19189a270466784050d9516ce2d985b88487217c93c8e4d0b7a2d9c5be8243258f0ce4586424384864b1619a8b48848700f46a781b901e23bec067824305920b3c76a805d09061a8429984ad09ee1bc2121c03d1a9e03bc0dc8efb019e4b1406f8891048e0864121841d0746486459b52c5840e07f402e89ed0a7211fc22d84ac848700f46a780f100d60ad4241853307fa12cc1218cfea58718c430652c180ba4afe412881b05314af61db83b500b94aee46c8cf69d2321442ec8e90a5730cec19a8aeaa56f35ec95792b6a3af17bc8eb52b79112221c332914c85130a2413652b583fe1d0a759c7eb1d663792959c1fd06214ac64458887255f1f7c8a652ad840a1d125d2c5570aba156c00d8849065e0cec19c8b1d15de2c1c0698ba4a5571ed430352a9879a0d7a6e4cdc914014a9e32e91a0a54b0d2457752a385c627c27c9c805115d15ee2bd83bf07823e4a2bdc849062e4a8c2bd8c8d11194a8e42480d5062d4a861d383a500b94a7e3c5806ca53b22341d9c3b325370ec402e52999116221c1d98c8ca52f12e45e44f93908a01746468f92a52b22e48f1466391a2198a5ffc6ff1ba21f245ff5293960e0d2c5a152919442257c77a528f908a20fc5da4ad7818e2b5a946d28d161a1dfc5c3528d8ef61e04587502f97161e04589404b809640ba8f6c04b23d947be02591eea3eb))))) (q (q (q (ReplayFast.packedGroup 6 0x150c2e08950a6ab21dc50a8a0f1d8e31347bd872926a94f1600b93c30aca188c0cc88a511561ac49768012a78705840c88140a78347cc18b53bf832201bc2b3861ca44f1564913861ca77b0cec57a53bb9c6e30c29dccbdb276f4ea430d53b5801e147c6ccc5671b314ece95e8e5385e2394a9d8cb911d922c4a8fbcb3923ee2c029d6cb9b0d36004c00792e10b82282a06ec79d01b94e8e95e8316a72f2cec59382dd06c14cf62a085650ace27f450589fb268627e2717c2dd1c5d4cbe5ae8b3b16d62e3c59382dd0a863f963828fe518612a1e6188b4a877701e41f940dd81ba0f2c2278779077615649978a87216a04fc1b6888d2752186c9cb83e507d24cf49d153ab840e0c429d1c675089e4eb49d5533d8cea1aac99e539787762a1c06e90b5027e4ea41b6888d06e64cbc22793a3272e0fea9d1c5590c361de41f793a30d3a1ab445480131d0e02144f686ff0f921ca45eb8a07142e2edc856884b0e324ebc6d991590f2e472c1a49098a75f2a4c42f53ad8d364cf6975801326794eae22e8f2ea753271c21e80729f9f3f3c58b53a796524e961968afaa67b3a1c4f686ff0f924cf29ccc589155642d29cbc45d00e14dfe5a48b0d06922bd2997c077272d4a765038a1710be30945a6522795564db25f4cd83244d2a1e1dd90b503222aac2ac936c87770eec6a88be9265e221c4528a8726ee234c1fd4f71971a1bfc94e4be981ba0eec54387a71ee235449bb83cb089e1de45f492e9001e424c3d5833921312fa66a8844f0ef22f6c30d85650abe4e7c50589fd13f227b4970927917d23dda7b8cd5126ee125422787792746004c0078ed51d0e282c4f688e30f924b847b88bd7140e49e43d39092950f0eec6a880dd07960ae41f283ef05620aac9c586210c3604fc1b6813700e222345434d83973e0ca45a64a878942113c22d805d0532079c3d387910f564dfa1ddcd5126ee03741dd8d8307fa35449bb93a3150e4e6430f4d839aa24ddc3bc83fd1aa24e8c2278a871b054e8e358861b273f15942b380729b071d84310861f0026003c74385410abe1a74505801b226e27b42df863b1b063dda543c013001e2a1c23752e98cea1aac34d90a31736225c5118a21196631f442f8b5d17122e5492d8b8087774ba49cf83bb081a22329d0c8d310614e7e6a880dd2716186c97483f52733229444352e99aa203749c5862125d2186a555c0a115554bee16d92faa5d301d425384a527160aac15c8079094212541e5844f0ef220c445287910f561e9c9c0939f270a104c20686c1273216dc42192e91f7a087c8738b16a733029c9cc8764a73f22941fa5399955604729c5c5650ace01c29c1cb9916a23dfc7bd8bab18494d8e5af8e4d17054d6e1978b229ef73dec5cc52e99fd20f2c22787790622079c9c5938326f5432e0f385fc8487090c5ac43c580b2016c1e240dd81ba4e5c00892e921961c4c39d9394a1974ba406e90cb272e00441f790b506da22342ac89c70c3619d409b82f305560ac41e5844f26c64d2c9cc87790f524d6a9cecb49072e2c8a9adcffb269a225c9ad937aa7373b1c7bb539988ce01741008298a6c74ba486590b506da22342ac80dd272e00441f783e50796113c3bc879127024ae49b184a523fd4d8e3bc844f0f564d8a974c0dd272e4ba40085397833206449cb536f865e2caa974c0752196156400a936f2169432e06e90cb25d21c4c39d9395002204f40cc9397938e187a9cac2f3056a4e3e13481e4a6eb0fbc1f88010a5d3432c06e8019089e11bc6a8805b09e212549ba87910f4e066400882ab07de0f94134806b05e64ba45fc938f03ca1eac10b5393a5722d349c8c33315f14e3e422888d06da1882974c7ab25d14e3619a8b50a5d31de41e5938125d20bcc9bf81e703ca2114310836d06223ec29c5cb8d172e1bfc9c1537585e60f2c997861f0c3604f41ba88451082157c008806b05720f941f781e514fe079c3d39374a6f72c345c38c311c6e3b229bac7790f5610069c08fe926f61cb42fe89c5189a306c8818897252610042ca8ad316b5440e58a834b16a1432e00c801522062114399846f1aa20164865861aa2070374881873b0f4a1e844e39374a713087c7d88b3aa6f32cec1a38ae8a6eb4dd49bc8199002201ac15881e505de407a9c3cb1106562c9a9bcc61f0262004403582b103ca212430d510381ba128424a84a50032113c2378d5126ee01649ba80150022050415c861f26f21884420855f14fe1b049c3910307e94e1e8db81e707961de47f4938127064dea9c2c8dd10614e0e33a872d0bfa2714626889721fb43f45b05381a6ba2e5a9bfcfe90cea1de441888df0d324dec39689c5189a225c9becb1516a20d2c5cb537b96b22d9c5c68401880217049ae5379802a050430f801105560ae44528830a1f30b8c87c5375a6ea4dde0cc81910c3d4dd600a801100d605041588621109207929b9c07726e301e41fe50e786b60d145804aab82ba050206ed0e70ab2037403b801515564dbe0a0815d26db12942c44cfb85ba33ea0eec8530eee077442550e78f3a439a9b5c33916094da63828b5aa6cf2e549b2c33916254d5e2af8e96a66f2cc42a18b2ea583129424a85b0a1cf037403c8077003200542378d5100b205043b083fc9baf4cdc5ac47618d62187a06ec07905e6037455583750ec21c4c39d879f0f0e) (q (ReplayFast.packedGroup 6 0x500c233938923fe034c6078a7b02320bbc01b5403889e4b046b2846f1aa201643108f7d1eea028408c4df59bea3dda121ca231d8e25647bb8242a5835024a0351f797022be42e68b5c975b28044ff8cbd189a2eb45308896a1cf0f6c59e4a6187b6439a209cb9d23ee1e443d5841311ba4e64a014413894e129422787791d422984312858301564fec96084132812299608e8a7b14ca0462a04cf9b27f54b062c184672582210c7cd8c0f1f6102ae5c68b9901563deaa03cb97280b0cec57e5403894a12843774bad967a2eb45c850e79eee2cda209c413043e439c59d51f7a3ee4e64a00c61b14c235429ffcb3707a62d228fbcb9d1d421e443d59367089e1de4530862507f228545078ec71c6631347bd91f71eee4d4c5dc53fd967a0f4c5a7538196762d341e99380a7f72cec1ed9380973b03742278779173a21042ac855f20a6359434e8e030f563ae440088af118e4a7694e9366a7f307d45944b9d973a380c9fac6531ac92e7625284a127e212549ab87ab01ba113c3bc8b9d118e4fd475c880127ef0b344184eb98d621acc75c53f5918e3a8445988010ffe204c53089c70caa188c9f9818708494fce0078140a7e31a7446286ef273319246b24b9d8ef24fc43599367089e4fcc5ce9398a7e74d9c227929ca7e34d9c22787791d4229845cec62507f228547638cb31eee2e245ce885e94c3186c5309226a7df1c640f1801103be20044578825904a0aea94ecb9b253a2e245ac8b671bae4f1a94ec7c91eee2f5c503929d10be2cea99ac1f526690fe66c583f8a7db1a6c29440dd8f4e03729f1c2ed23e60c4a60dc2ed27d903769f1845f01b90fd642b85b081bb4f8c22e8c1b07ea03745e7864d0f561e4425093e3087610f42b2844f1b4a35741d893ef0ef20fec1e582b105560a640f391a727d72e245cb8b11171e4ba687b8b4ca34f3fa48d3937b0bfa1cb44e28c4d26e22a1c1a585cb1615469e5c68b8516c2172c2fe4c1b81ba13dc3c883f527c610f421d84a127de1eac25284410aca18942278779234e3a84311864f18360172685cd0b1d91440e294801298370dcc1b683751096306c99093f110b1306e42583cb270221648818fe907964fac9bd82ab0532079c39689c517ae306c50b8d8b2761469e1fa93e3087a10ec25093ef01ba13dc25384a50882113c0cc83cb0ef24ba48d38012a7df0fbc1f880130d621ffc29453e38f564f8a9f2c6ff16cd4f8e9f1846b01ba4f8c329864927ca49fc2c18559094a0fd427b83cb089e1de424a879127de0e949fa82ed27824fcc8ac81e7050e080442c8a8f06fe212c09f86fb13da17f44fc53f59f624e029f9d27f074a0bb49e09159050e0dfc30a93f18eca16ca9f7c0dd09424f949f186530c92156446f8fcf07f636960cc8da4a7db0bcc10953eb87f606540cc85b2a7cf1ab49ab8bfd1b214f9606e93e30c920fd41f4865507e206fc93f8583094a13dc25393e705264f949f4c2ed06254f9e9e083e927cb1eac08e840ca6af1ab49ab53c185da4f029f1c0dd0f3a35929f0c1951da94f7e6f88b30a7bb2cec7398b269ab7233c6ad53db970a2d845958b511a6e2bf29ecc64f00b94f5e5af854316d94f5642182ef05e23e1a9b8d37116c14f365ae8b3b16d62e3c59385431bb61c1416e910aa6e330c45ad535582d605b418b51b3a57a46ca1fac79d07e94bb610f8b2f266e2542915cfb316222d3419e8b26a37f173c2e08aeea1eb22f46ad4e95919248aa455d32d164d22861c8838b163110367d98c0916990fe659b8c9316910fd606e8e950c9222842068199279a0fe406e88a11d2a194c2c1864909ee18941e5844f0ef20fd422e87ad0f2a22ac8df90cba57a0c4a1fcc40d0332228406e8e950c924f34206819901ba3a5432484a10ca6228493f857d0b06156427b86250796113c3bc83f90f2211743d588ab257a29ec18c83130402210c7c343f987f2237c7e7c2b925d922ae10f8b37167a1f249aa440d9d2a22842ac840d1b4a0ff2209ca8b043e2cdc59e8b3b1f9e1f2487a440d81ba3a5432484a1092a156432a857d114222ac93f8653089e129c3d382b1057201d41fa840d0f223fa2206c77921460f2c3c887ab222e4e049bd840d0826480c95f8a8f219522ae45485b3138e06549b848a98b663dd431148a181ba3a54329857d0c92113c3bc88a1114a22a4250886b11554f4e5a7833116254f465a48331161922ae35886ad115622940cc92ed1d733a1c6d98d3d8026004400789ed15261f2469e8f6e91433a542ac8da501ba49fc25088a11d720fcc9e2c8c70ffe445a75ccda5138e003c9e186229b4b01dc0c889c70c45228606e8e95094219542ac807900ea0ae415589c70c46050445087911b49228645088309d2b037427b8d510942359474a80170aca4f0c9e28eb90c454f369b886c09d733ae40cc93cd07f94e8616993a0a79b0ae415593cca79f4d6c5c453cda7420fd275cc5650032005c45288a91112453475c4eab96b23aac5c453cb939a2f5c47b8a0710be2d746ed8b6aa78b037427b84a7094a3a546b284a1092a35441e5844f0ef24f149e58199279a004c3d392e8a79b1e9c8d3c2ab057201e40cc91a70d821b5c41851a7856a0ae41e587790d32469c339816b02ce4e043d5811d1f354f2e06e8d511aca005c9e185650c454d567f49354a7932d7c5b68b95278f) (ReplayFast.packedGroup 6 0x500c358889f09423e42a01c2f30c364fe44e3826700f24d1a9fcc61b0c3a13ac09b805c949b064c10b93b9206236644fc84d314994e3e09e8380a6b30bcc38b933d266b08c400849cd84ce079210bc7a7042d18668758df085ff27e44fa89ed266a277210bc4d30326085c44683a917d1085e06e81930f3a1e442ac846f00b6134c3d582170abe129402c84951aa212842a0844f0ef23fa49ac82ff271e186217fcfe917364d0c2fe93ef1eee27144e689f111ee500c17f8df4a7df4fe458946199092211430c83c911ba50747c853598ab21eac2b3855f089e1de44fc8a0b13ea27b400d89dd0b824d629d8c34516513c961ea8b4a8c334e3c424884506f63ce430c933d0dde20449f649f393c21f02269c19301ba0bb426989f309ee160c93f91f31e4a4f024f9c7a713e54dee5a483d526f527ce25289f2a6670bb41d19158a36b1f245a450a388da4f024f9c4d3032603742ac8589019a03548ff82ed08ce1eac8f9805d06f2099c4fc89f3069e2772269c19305da134c27b8d6523e61cec1884bf3a78e006a269c4a50f4e134a4f7c1d50621134e3c891b508de134c0c98bf901ba50fc6cc82ed089e1de499987ab13de2fcc851855f0c3642dc355801104d20de41c183a3288237d45ca8b1306962d3a851cbf9089e11bc02d944719fe428a9afc7eb243a37c2851cbf9089e4d0c9d890a29f23004499e8f91055220c25f9d1b501ba064ca1f8779089e2fe46cc846f09a64ccc3d589ef1fd2125425082ed26be41f49ab8b9b17e6186c2fe81e7289620fc9f745fda6862e6c39685fd27962d745ca863b1701512e008880105da4cf415488312893227c425534397362e2c5b38dd71d5527be4fc8a0b13ba27bc03889ed005a26ac4fe807300de27ec37e8e4d0b9618ec9a18a010bfa151c2a48c5718fa33142bc815510f54cce8da846f00b6064c5fc84a101ba50fc227877928461eac9939333288f0bb410881d506f20e8ca245333889e064c06e943f17f236648da846f0f56128402c944723a20e8c0dc9332a89351049d8937ca88f1de4993937d284651049d8d35d2886511493c8a01140e32f45f28f77276151165b48b0721ee2d0aa21cb5b160a43dc5a0535d969a0f549ae544197122c341a58b48a71f04f434f861ea36b1e848da533da71e00425f9c7790a82210499e90530d6218645f99342a64f1a7499351b583260374a1f8d990e760bb43d2846923e64f041bc8e690ee2099c8da89f8a87f0bb42758d5123e61cec1bc8e69278204fc3b88267275150f65858331168d3d3603c8f4ca8770cdc5734e399c720c9a67ac55904da33d485a5439961e50de1988b4aa86b0cc45a441938f4e064aa19cd0b16b54ce699c8b6c9a17342c5c84053909a2304029543186722c02a17c3311609448e8918c928b33150c2cc8570a85b324c3758e08a84b210c18852d1a5a25092a15cb2f278e2cc2a12c34b284950a65a093c71685509e43d88a1162e362459654019142500458b5425960e49e458254238abe1a6430d542196020d2c59641938f3a064aa0fcec91c6e2ee2839cb3b16222e3c5ae8b6b05c63b24382854320e5507634d86eea83717b48ff5179940227fc62b8c4d11261fac5c88b6916b645e45bf5419912e1fac9ef40a7814e00da633c55f18cd505e59e8b350c762cba9efcb3907a62d2a9a0d341172d419e8338b6084df09bc70493df166950561628298a8272cd43408b30a82302144e190cf25d5503e14783c6a81b187431086b1138d502e5b488f315ed50265768b0506922d028dfd1bf16d62d742e18af8a37f46fc5a985c915d9501e59893391ce5500e58e8b1b22f22c8283ec6b300ee03748298841138e41f2a00c39716594fee19a80849dfb057c77e5343a126004489b8e872686282a9ccc2e3133146c60b491b0a6f31444566536796220cc45a6533996ca18ec5a951a7938e2e7435888b2a1f34de458b50e3927207e2857c09f006d40a61e68b409a1718ec5bf4c0f9ed62ce25d6c8b50c362e7629089c694f70f6c7b5903906c529861ea8b2c904b06c48e84413a0720d7a200c39106c90dae1778201268d09be5a88b431be22d1a136c61b08261882121c2db2051064e2278779173a064c4228541109215642af85671aca11bc2508d5100b2016c25284a70f221eac1218d5d110e23445cd826d0c3e19d49be826f1ee6288c659836b10be088c588426d9736050403a806f04da4df411b826f03ca079c20090af162110067f491a70bfa4ffa137c26f17022e3c5b583c58d023aca137cb9b10be281c5f28de5161e0d2c5a542439fd2016412186751c5609bc59d8b89172a1f2487c426fa58209bca048fb1023606e41e293671ee60c4451181e71d8e2984200426f97364fec5d6885e8487187c0a08f75030e1bc4851811b2811064e12193f52802129453d846f00b6354431080591efa005413787911b8a02b45ce87ab01ba08d499c81930d564fcc4438811104929ee85a90e30827064c5554243973a113c3bc84130cea29ec9cc869f0d32129425387910f564b041218b8916222e545c78d0b1eed090e9608bad181e50247d8920303723dcc1219366a5832e5c19c8b149edf06e48e84ce786323eca607cce7181e17b47cd4ce796762e245ca87c91ed6339c7b74c0f9f3647fc7d84a7b88262e742278779094a129c3c887ab2582))) (q (q (ReplayFast.packedGroup 6 0x1594311876500321de499087ab26fa08d49ae84d31022353408384a71f61306e1ed913e975b446c02e4a93960e2da41118cd093f34f24a1592d12851209e17683108dd31ba4211482384462c12269c5650c4604f426988231ece004a411c53727d9134e41382c72205064e3d38192894f4f0417682872735064e22e8192842f1ffc45988230a51064e10b80dd0426414c0ef857d09ee11ac24a93570ca6192493f85830caa113c3bc819309a61eac8f684a709423fec09f813d031e27e40df93f693f33e449e28d3d2125085e22e8216936b09948814217842e156410981df0afa13dc23584950b62210c329927f0c4a037422787790326134c3d591ed027e0bfc13380ab06f20e0c9508bac85ff00ec01b85b2842f117410b81df0ca611ac93f85590426037422787790326134c3d582ff027e3ce4179826706f20e0c6fa42ff8c463cbc89e82f52751085e22e846b03be1924329927f0caa13dc06e844f0ef2064c26987ab2542085c1bd8379027e099c17f8a9313f1085e60d82f305ea085c0398ffb00de34f44fc46d985a64a8414c46d5a5420df2109c7a7042518465c18b3522462d1a109c6d501ba077c1098bcf136a1844a0682c709ee4fbc3c887ab0db2500c9f54bef971e2e249748b108db3234c4ce841e8daf0ec45f746118daa077c109864d179e3ae430a862501ba184236ac1df04262f3c4da86b10d6622e425080131002488a308cb9b0cea113c3bc87910f56184436a9073172d1b5642f89ff1aba31348bc8b6f278e2d82308c3b11cd23574915421383be13dc75c82130ce605b40b3816b00ae26d421d8019002e185430880dd0daa1ab435793ef094a129c3d582110dae0c649c446d7a3da16dc08e80f48dab077c75c8213136a189422787791736117c9e4934327963dda109c1df09ee193c02e86d90daa1b5c4da93f91d72189406e844f0ef20b1c41887e927de084c34e86990d3e19d49e480ab1126288463e83f910f60e0c94d42139d72077c27b93ef0f5626d49fc86d70daa193c02e82c710621ff4159869d0d32185431280dd089e1de489e837d07564a8410980aaa7df117c4da4eb988ba26d25f9cbab1b5126d60ef86150c2213dc31280dd089e1de40c984d3094a47b44da93f5179e194c9f78f2f05ea282c4fc8f8717e526d627b861523da184475c846f27de0bd417989b49d7313dc30a91ed094a1844227877924fe1924797913d05ea11ac75c4f2f85e6099c1c04eb99f0e01c475c8f2ea83346f418954158be647faa06c6ab0d5e004a9fcc69b0d3e004a9d6c2ed10954e0e17683a3253b0de4153841e842f4a8410b805ca4030b3421141df8f4e077a109cfe905b23fec9bd8f772886511490089c483bf077c21e85650426186a673c7c92259084e0ef843d0aca005c1098ce70c4242dc8de888c9f27214c7c9518d91e62bca673cce70d3a1ac425081df0aca10f485b80130d5a084c22787791f22117c22e87ab2539339e06e81df042610f422f85650c42005c7be815b00ae42dc8de826d0032113c3bc918d0f221eac9c1821119ce4e029c1d383167d4a6e46e869b08460b340095179a832224a109c1df08b6084a1b7cb1b03ea2c12109c1df087a1594310813704264a6c446421383be159421e8621026e084c356869d216e1ac400984a10f220dba2fed179257d0dbe22f8441089e1de47f4845d0bfa079c22d880100ba099416388310532227c1b7884aa73747cc1bc517998360de287ec3a5042f0994a0a421383be10f42b290b70c42085c3c882129ef70f545a644619a422d22109c1370426117c230845b23e511863bc844f07064fe422d92a084270374227877908be084c176837922f22e5c7bd8bd7140e217c87e846106220a1c02e517985da0de4129845f1fd2113c3bc9179172a2e3c5c48f770f921fac4e289df0f8145e6176837908b619d400c844f0ef2017413280130d561a6c22e93ad22f2217a109c7ab04253ef631d8e608427117c7f486750032113c3bc82131f7a116c22e805d257e099400986ab0d364e6a10bc791042d500e19a83391605085e0ef843d0aca188485b813701ba085c176845b00ba47cc1bc8265050a5034009421783be10f42b28621216e117c09b844f0ef2128422d845d0f56017410b94030032084ca0e801304ca0b1c14c541d8a4e445c7d9935ca81b14642938830a8070e0c9508df4a7f32e7c83e53f1859229329f7c73310954f3e42688bf1c4d077e3d381de9ee335fc2104f2f9f0e3cba79ccfb313f1077e3d581de949b08ac15d41df83be064c2698a4d111e234c9154a4d875248aa10bcb9721fa3dc20efc7ab03be1e742698193042e4fc48188621026e42dc33a8791149a0bcc7f480dd089e1de47de93cf06f23ce4534826703c64cf402e86ab0d36119c9cdc5fd17364d0c8bc93ef2736217c50a8b8124b62d726fad4411f6637d45ca53cf889e0e0c7fd8df5279d4fc63c881df03262934179879d042e134c06e844f0ef24fe43d5826706f20e0c1d883a51f7a2eb69bd8df51ff5077e3d58193042e29343ce879109a603743bc84a5092a12849ab8bad1c064fc4a06813705e6113c75c880104d20de47c883c9058e0aec41881df28914fde08a840c9f23200446393f6975b064c179821701ba2eb49fc883f04ce44cc7c8507d972a37d45c44f918326085c179884b20fa) (ReplayFast.packedGroup 6 0x4bb4911905310024f8240dce03255e206aa4ec07700f21ffc1f988b29c034fcc0098e00901320244208ef0901322b44048e02a93716f45cd93570abe1ab442a8e470b694a8e2a192a2a9330fe4a0b8dd70f9230945a0925b168d525e3d59402a92b1a7432781b70de94ebe9d78e86a6db15648d8936d132d4ebe4e1800f002642b40088e6b18fe4eba913c655244d524e4508878a44f156430e8131244e5242254cf9109521612a48c5590c3a2aac2c6548f8d8e38da839c05720e552364218312a9171ab46c8548987da1acc459548796da4ce45a18c931661517e2a190f31bae342c31d9417159a517aa42c3f126ea004c0078a0aa90703bc01b5481968e324c59a547f84da265a191c323132551f62e885cf16ad51ee15781db047151e609f8072a8ef17c42c251fd8d0247f2a3ac333169951ce26284c7091d51c62fb80cf036a3beaa37c20700b9518692f927ea7ab1564a3180d326ba518493f53138bca49f4989845d27a951b619d8afaa62749f4a31931322b1091e1158246a8d70cbc594546982c605941894f1790863c5c9ea5467866a2d3a960c3a907ca107a109c7ab04264b02a32c8d3111e109c0d98cdca8c717c48ff5461a4be02aaa2fc6fd197a4fd43228dab1eee114c2b6899305d60ba45e2481b9116206c44649cd85e62732823c199208d5176158837aa8b70b744f8481390260b341698f2f00ba131429454598166373262ccc590da5515e13283789af7194c6bd888719ba267c0af90b5132d44de0099136a8ab4a841f28422a8a7005406c42138f56084a6e2cdc505ea212aa28c1cb1b7d513e041807f0da1513658b90cf1631512e16a88dd257a107aa24c63f0fa621da413c3ab040e209a876c7d521d94fb646e8c649c6f2cd47398b2097df2ce46498b4a946b282c31d89fa85832624a244213842635743ce93ed17dd084e9f68b110f3a2e243bc8b95146a15642ff82130cea2e3c3f58f6713a23b22109cb8f0fd62b6453182c1112638dc1094a3596ba1e745c48b9516221de45318aa115b22e3c3e486fd1d92274465e8c7d20563ddc9fa8d8b08a6191451a4f3985ea3ce28c1c3d7230525b60248bc7131e2ebc296896c97572b1c3ea8baaa8932ebc29681a30d992eae5d58de8a88f2b1c5d5919aa883003c84c41518c4a2f3c2b986cb0d8e09cc0a8543f8a7613f2a15d14d111950a64c3852ca0934de456085cb1599088611087f7209150762738728a81b192c27e4a4598fa32f43e98a4525014fde01980310eb13a0e1cf8e829c831de42278e41015530561438c14a3073a9c8c153f588aa1f4c39453eda7da4fbe19c8b0e8a17142c8b953ed9f621de42ff87eb27da0ce451d8ab127de224c5118e3315a60b049fa8b128583224c51089e118fa288c7638e5f1b523ddc6e88c0309c609ec0ac8509058245ca9f7d3ef27eb3574a0153ef8cea1fac58993ef13a228846f2831f18614fbe76088491ecd3b0665e8c7d1d81166e287859b086611e29f6c79d258d4fae46e93d9837235329e6c3a9111d4f2e29f85dd0ddd4f260e587c4a78f19248f04f6793c231f46c58f6718054f1623f803aa737131c0385389819a265a9c0c0770d3e11229bec90b144946de3ec864d236d4d762f88ba2a68716f45cd8a8f174715645d152ed8b7612742da50738ab2035483952e987220b741af52d18d2a227295fc3a505160de27bdcf7b172d4a6e93f8d7ca44b04dc1e44f439e863622911c6b12449446e3ff8830a2070bcc1c082bb027a00423b1c2f50ec5424e3768894a0e749fc2c644a585da04fc2528bda9ff73d9c3df4f8f8aca187430d8137098e01727b3c625096e186a79cc13f17b644f41bd862324fe3aac0b684ed0ce508d65348235041d3cbe00790929d7321241c04eab8c964f62728c5e126412a4e899820e93f30f9490049b58fa22f0a454d13d24fd2046149927e8e5b132400945fd80b63e3a252c62309da47cc250ce6906fe0ac413543b1969a0ca4593423585260df210bc7110e2600da109cad3171d077e2b28013027a188a0c9d33b08c103763c880ab8f4e064c3ce81df042602ac32684a5092a189406e821726ae2e6c227877911721eac45980090469085e0c9879d1aa2077c27b846f0aca084c0558623002e196410b814100ea193424a84a511522f3c31287ab173611bc00c844f0ef23fa413893cb076200248a692bf03ce1cb479743b197364bb49e6421783261e746a881df09ee11bc2b282130156188c09e8bcf0762128424a80dd0f56085c44442358fd23fa49e5823510be281c5f28a931d564f1c1b7872c846b2e3c5888b891ca22c9a10bc811136a17f2055c7a703261e740ef84f708de159400b84a5094235441098ea10c46193c05582170282061c46286f6842f03740ef84f703261e74237856504263a8424a80ab1aa2188c09e8217118a004c40088b28157077c27b81930f3a11bc2b282131d42193c6a88623002e129425084950c4a113c11a81411152061c37b877901561eac46e89f9270108d611a81df09ee064c3ce846f0aca084c75084a50942189422787791d724c848df93c927963ddc797ceab16cd3ae60c981df0f3a1eac11a8625089e1de49be935d26f6510c9e394449beb2d341cb8b2689a73624591423583be13dc0c9879d1aa211bc2b282131d42193c02e84a50942125406e844f0b66)) (q (ReplayFast.packedGroup 6 0x497c0518310a98b232c98c8bcf25614abe957888aa9872c941958b0e8147028c06c54c1918232726fdcdfb163952fe15a8238a97b2d3c19f8b289e733ce457d54bba8d21082614c2ef185152e607c80b0a96f0a341478316a943003ca5054b58f4e02aa952cb07254a2d0a532c0d30be62992a59c1d3007152c65a4933b2245441e8838b0684df1fac13754af96be2d045978b5916c22fb43e491dea95b2c141958b1aa957005c07a54a987b62cbaa4dc2e3166d525e28e9252a9171fac5b7545fa1d62caaa2bd353171920c67558830a83b1f8c32b8886a7ab2fac79752538c36494c31153c785c6412a788c85507763c429dac3eb07da3cba7edc63b1fb54be6171838b184a0f3497c504ba0962daa101c7e504061d129d9cb0f0e0a2c145838aff0a86516a4cdc54313354ec619a8b2ca75f2cbc99b8572877701dc1dd536d82be01729b2c64d117645d4778534789c650729a1c8c923b549562929254a5df11fc92c52eda0fa27fa7fdcffb10ed45de8bb9466a54703c495c52338316065408d5227865e2a2a8bbc3eb07da3a1a84cc2cf083941f659e8b5f25462db2829c85524653ce65af8b6d22822ca2055c79d01553c6e40083eb116539061f8806f17eb159c79c4a9b96b6342c5f748318c3a1bd440dc18702b64fca409c33115fd12a6262805c892b13b4311434f86722c1a0a8cd7d132e064455540ab8426054405581f591724a5406bcbcf0fc24792055c15103ea2e3c5c486fd15b2084c3bc85ff172a204c33a86ad0d3a36cc14d83ef0156231c1668e271086202440d88a926da035c1d1933325dd035e0fa8213102636cc05582cd118e2e3c5c48b950cea1ab434e829b02a217fc3bc8ad90dfa0fbc71388431012206c454936d10820d3c95f87e709f213bc4cb85851b32035c0888424869f084c0a8881303ea36cc1f780ab118e389c4218b8f17122e5433a86ad0d3a0a6c2ff877915b21bf4404881b1152210406e84a8815707d41098151102636cc1f7829b0d5a1a7433a8b95171e2e2437e8ad90ef217fc1a782ed1012206c24a80ab09f21f9c8f99456903726f44d087c917022dac37e8ad914c61de45ae8b9b0a8618ec92d904d0b3e1b2c7ec8a15013205d476387ab193636a40f58b10869f2d34593833d069d204e0fa8b9502a22e245c782131c82231c1f48812901332f463e89e122ed12560fa8b4d07624d743d58c0882a312546ae81f5169a084c24a88b925da2dac6bd8b5d0a862cec5c78b890dfa2b64531877905c6202433a869d1702526c49889f1133226fc4e28995065211dc6f08b2702a2206a404c213117220245e79319076112560fa8b3b171e2e2437e82130ef22e5472083ff118e4bb45b5849516ba150c41888130cea36cc14d82e30d3a2d742a18993134224c44df8aa11702526c31d899902a611dc365904d11e605d44964813a0a621044094831918e2cec5ca83ed07d63cbc6d982e30ffe488c49889f122ea210c50a89c50f92362c6d48e6b0c4a079c593861d15560c5224ac1f5042639045c78b89172a231c2ac8495102636cc16687790f562c441958b271e3641f4227935d066e2be2409c6fd21322a6c4e844958f5607d45ca8b891c82084c1f683eb118e36cc9138b8f0dfa1de4588822306562c9c4098471092a1d64a5489d090273cbc29a8213118e488c41f88430ffe36cc29488130e5a131441887e717ea0a549a393b300e54b1e46293c6a1331de445987e90eae088c1a74e4183ea2d343d58331162136c642a8f10869f1eac58841f5869e525c6ae8213292e231c6d8869d03ea4bb43bc853f1c82217c2de8e95237d390629f87ab118e280463e93650d3a362c31286ef0bee3e6a6d8d4971aba525c1098e4107d207d43bc88c72936217c50489c113fe281c5f28a0113c231f465e8fe90bfe1eac6d8867520924d948bb8da91eee362c16c82ed06de15b44f84db1918e1de4829884115362e446d88b129c83525c6ae81f50ef2084ca4b88c72936217c5008c7d13fe4bb47f494a51c822cf49518b5ea00f200476a4e418ef2217c5008c7d294a27fc68a8cbd0f9236a46c58dd10e6209eca2f87ab26d507d60fa834f8f564b1a0fac213292e231c9e38213292e231c97687790f560d3c0fa8a0110be4d0c7d841f5a92e084c1a783e90f56231c6bd92ed1fd21de40fa8b9117062db458985c510be281c5f28db10d621acc74394ab07464ec26d8cdb1116507d663e8cbd04260fa41a98559118e0ffc3bc87c91b523ddc6c58dd10e6218942718159070609ec54d86b10d6652ac9da8013002242644d581f507412a6e7b387e911650d3e3d58213292e231c9768779069e280442f8a9b27aa3ec21a7c213292e231c6bd87ab1fd232f472093af1626401c9ae834f15f54ebe1099497118e35ec7f48cbd1c8231f43d592ed0ef21f246e894a907061ac435994ab29164ebaa55c213118e0fac166841ea95331f46c586250ab23d9c3f494892921492623a9248a94f2d7c2e08b6ca94b2d4c5b2925b16d94f1e34e93c6a687156454d934328c6034c05584f924fe0a549e054a3961a2d2419e8b22a943004400989eca5db1ab497651779b163ddc6e887c91b52008c271838302b209ec1bc8dab04a625fc3e091770f8522a630a88a8a93f2f6c2fe84a4a9174d747cd4dc59b8a4962269c4d316914bb62af88552916) (ReplayFast.packedGroup 6 0x45962fd8efa9fdf090c04b83430e3652d482a91651672297c54e8b5b28662dfc5b48b2517261a047f74f0b9e162c6a8b2d4b5012e090c82a9165166a2cc499b8b3f23771a0461b5165a96a0d0c04b905522ca09562fd8254a2cb087c834c8d91e0a0b5441f884129a2186c30e8d551afe271c213873f02be33b282ac8d91dbb213443449b9a0aa2d3a04bd4eb012d2286a6f8edc812f0d0ca5a88a1169e025c199833115f62c4c1058f3f007a403c128881f1a11025e4508b5f16da150c5c88b4f17062a945338b3d06861c6c2ff8b2905ba26e45cc935127fa433c5118a211236346c498895f0c7a013438387091c5e025c83449b991422d3c59494b5109a21b419f89b8a0ab0ca459449b98bf62bea450c9b9169640b442683430666403c57b406591422d5c5a98b4116c22c6ca6983d30d02190431f8065199e44b413c8a2112be4ba26c9d4fd1b1126e61a194b51b2626e482a9165166a505c864cb3f16621a042df8b2d266e2ae45218f73144628845138ed71a3631f44e093af1dc2167c43d91a509ba11dc1cc90c8a2cb52d41a18d93137241548dd85fb10da20fc421926922ca50f2a74c331161545968b28b430b7e53a28b2c63b22ca324aa74c63b16862d442a18d35196146eea5a83431b2626e482a9501237650be1998b46a37718eca80933122ca521c649854316a21c143408a6ea2cb0b8c1375055968252bc2fd886d107e210c934942e9373364c4dc8b35282e2cc459f94270d02415450749b99b2652d48b285fb10da21044dc9079848622841378879284e521c31d8543168e2e141e68705126241e2137ca15141e31341379067237526e65ab8b5329d218944dc5165a6fe54048b28b47067e2c828b2c63b0e0a4592a80caf315d62bbc57e94e78c76539a9bfcb4126fe2c6a76dcedb284d53fe1dd88b4a9fb46ec50a4f69968e0ccc57948c1909a23047b454fb91b621c2a7cc329165553de46d94f58bf221c2a71c8db29c553cea768b42a9df11c429584aa86870d0ca75c8d729c752d401354df865253761968aeaa22742c48898360a9b70ccc57b54b195d20ccc59654af95da0ccc5a054098bf62bda9bfc33f15d90d0e1a18d93909a52d46c9515398062d62773cafd065a2caa1a1cee70685144e1948b208687144c5c28b8316fe0d0c13786eb293140b6a1994e297df150c8678ff51441144e1a1851317222e4ca1993df17de283c6268ccf1dce2da2289d4b518aa144a773d4b518a9144e1a18513167a2d7c5c58b9916da4d445a786fd0a862aae7e690ce8a270d0c289863b295d26e630e811f137101965258ac10092263c482894f16c22d0499c8681219e28a447c8a2713820f4c2de85fb28122bb411d81a90d9e102429680650101144e1a18513296a534c555886d0b7a17ec7f483f9142a283c50c8ed71a3631344e08c8904de3dfc9a28aa9167e2d445c68b6f20ce2bf47ec845508a606a417482eb11d23b9c3689029931614b2555d4d31082187408f8aab29ae2cfa555caab14862ae4a6e8b30955752c4a75838b1926443477a49b98c762d845a0902905c6348c1c5902c868752d428986111372210430e861b11b221c41a185fb05aa35fc6aa8427084a057c0c883c700d60a4c12449b9a96a30d2308c8d9296a30d442088710c3a186c55589b90c212aae06c948d13734af4277853b098a20ac41a82ad100d0366050815d01b11846a468111155606442104513a6fe236431285ff29b6454c5c18a95159a2df45ab8b35170a2d1c30894810dfa0e2c1e9942d0a26285450787f712ba0b8c1b0893102fe150c4dc54dba96a189462a94e2a2a7454c42894b529b621b26d4c77d1b51536e2f1915297c30b6441d8be10625454e9bf88d90c4a454ca6994df29a653bca6b5153a6fe2364a6d862529a6537c9bf88d90bfa52d443688411d4253cc10f803d22a612c429a8829091e094400c8214a9e7210c42085fd24c252d4a46831102d619cc27d84ed09e6494c3118aab00ee01d40c3811b100e20bc12282d6a9b71894a6994df0c4a536a8b2d16529c32d4457e833f16554596a7082dd22c9538658e8b2929ce2c62a69d4e9165d45966b08b6d26a22d3c8b28afa9ac3509c50a89310a8635829bfd4b529a618949bf54dba9d2538ca6b85fb29dd4dfe438886910a2538c9bf94e114862ae45988b2f167e2cf459b94db16695386a7194f317062df4a708b56a9e7538ca6b94e91e7e53baa6bd4d7173153bea7794f195f60ccc5a754efa96253ac891868129db0ccc57754eb9686291c55e921d196153a65af8b6116a62d04a73c68122454dfea7194af29ca4dfca6fca431572537c59854e596fa2e1458590f7168d4dfea7185fb26fd538e59c8b9117264d3c8918b4aa9c32d94a4086fd0a865352a6fcb3f167a537659b94db965a536690e8d22a6ff50249e9937f29af2d445c6906719261bf4a6ac2e31c854dfe1ed92a5199e1a04891937f148e2af490e54d3a96a534c16a94d1a99e534433954cf89f6533aa69d4b5068652d443488431082533433984fb09da13cc311882b106a0ab440380771556050400a8a76a9a305b40b38426a99f13cc41a434390e217ec10f8b01162e0d0c57454cd876e05aca464d619ac22d0aa65c0170ace426c31154c982be0594224861f0a2a1bd2a63c21f1671497e88585709fff150c7ff40a3852a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c33a81cf1386279421a4fe791263f5e5118d3985b624c221acb3f05f210d432688cd110e222c14b83c302ca23345f74c91a072288a21acb2d167a10d43e38bb7141e31348bc41cf80ca073c6ae88cd0c9a222c17c8887052e0f0c0b28bef8bea447a0e7c8d100ca1a7c34d869d0cea073c4f2c0250f4e17d429f9241007e45120e7c2dd0d8a17fc0e789e5158a2dbc5278a8d16862db489183d3070a190c32290cf144628844aa893118fa257c2a485470ade42c41af83071202071c47449e58a860b7417c8bef13e2264c5078a21292650443e3843591ae1e9c29f8d38839f0b745a08ac114962d845af838522460f4c89690cf09ce288463e895f2225019646886750bfe019441b88390e0a2a745bf8b5b14be2da459c85bf13ca3b6c5a5838519222e4c9ef90cf239a288c5108d1b12be3b2c2cf836106be10d48408fe7039e3fca648cedb1696213445b833f15ee1bfc6488b8693cb1c145b48b5b167219d417c8b9113ca1d74a638f3329a51d7642688c30eba3fa24f2cb911a162dfc2df8b3914be20dc5a58d89142a436c4f28ed71a363f5c2cf4f4591b20b5469386c103323d1276dcd5b1fd1279641b82f90b7e18eca138edb21b628540118ed71a3627942cf4f0b803a3fa275dc085067e472a032c8d10cea019454e8b7f16b6297c5b48b390b7e150c16e8ebb1e162e4c7fa8931126626f45108a1511ee54746ae8d0b10de2e42785c6b10d661b74a0e8eba80cb23440328d5d0cea3c2c5988b2f166a505c70c802515d13c2e01282f91aba19d4a8394071e15544e8a08afca80f544c5b78b6d280e54863758f6aaa27544ca8fc32d15e5544e9d285432a21541e99886750d621acca0e92e1239641bc83c541d909a0fac9ec5079801e004c83c53d9917e4ece40088ae9e6717ec01e87ad1f521b040cb818d1e654dfe45b884d0eb941e60088a0a80cb01946b0c329165901964688d6100ca19d417c8e09043e41e45f7932b91963cfa5f7cb4f16da2fbc5cc507985ba53f47b98a231262150ca79506f8a8629ba704c7a71b7135860328b5f1c1241e46b0401d91961e6c837801d283941e646582f91e7e087a704cd111ac1364e4658c609a231e9c6884d6185f24dfa032c87300ca4cdc5969417180f0b6c6c9426f90e64ce45b791231685019616e887305f2358413794990f3641e443982dd04de526417c94270c4a4cac3e3821f0cea2d045b08bed00ca30dc7048c070a82047c41f862120621cfa6b0c84d117e1d746b0532f8a9a11d44cc4d61917e0b7443982f9293228545078931265e150c99c8b431ac20cf479f93b2a65f22fc17c8b41067a4ecc79f94aea64f0b3c1048df891a3541c46888dd012e0cb49ec8af8a223242c49748d1aa0e4c9c04b8b4d0c9a234429f833f22221bba993c097171e1c1404b8b4d012e2e5404b8b3b16ba2daca8382f9264e2e5c1e9932ea64f150c16e89f1141e324c312833f15f214fc2fb9326aa0f025c5c78705012e2d7459d95132a0d338629d8ce0aa3b02f431e8572aa3706b4212550785f2541a033c54500cd137e2df84de91ff1fcc47f5519807a5462922c79d248949761db925ca58715149614d7191a24c6477492b0943f235450f8d71133921be288886e80cf007c033496d8a2225b226fcc8909bd54662f8811886d720fc1b549e580662792960c2c92581417623b905ca2df00848b7529d87ca4a72250c2ed0941077638b81dc8b730bb42dc526d80b649b292ec05724b9111e3bd8446a39b18f48e64f5d85da3d729c1c3e5270508863be82208db3016c36c44a780b6129a67ac58319e94efe0cc93bea67b0bcc99e531d8e0a4c72982c5572609493e00c924ea047189c8114acf86a62b3a78bc8491e2d52564649494a627155c98953438d524d0a9d0c7e12741100616e8400aa2f0bbc9594a6d90a629b256bc55d15ad2ed642b8bb49b5b1c3c6d6523b90a648ea838c53f20e148f642b923c9adb23246b64c1b86a6306a450c3ff11413c6e4638f1a84071c4c10153658d3a4d92285c4d70a15360e17c8d82a5a70bbc969551580f248fa8b9c4d722e52b6e3878ada80970a5c025551397022dac2a195111aba2e52a88c2dd0c76390c739550f817a18f4519550d8d06542e0d186caaa131fbc1138cd0aa0f025c1d855059c86509a81cc24312610d3681c834d169a0d1c58c434d867e0d34593503995f22bac1a08ae69c130f4c70490391c5d540e5908ae701ca3b2aa7ecafd29d70ccc5a854e39682537e1948b1a9833214460c54cd963a53261948b429a330ca45a84097812e3574a6288cb1a3219344e588871dca532466e506f919641bc3ec888729c62f3a68cc097119652d468c8097299a3574a5a94df2961538e1478293106a127c6e554dfa98a232ca7194df043d538e4658ef1108221a2a6fc659179e33741688889105a280c1498807056e0922a66c097296a213445b8868a83b50743ec8862990f24840974343990e2d4a04bc0971e7a0d0a308cfef0416094412682c90471025ea5a8097061e1842965c4ef0e7d47c641f900e997f2d4c9988cbe9b9f153c6e74fef840a47c23a9c753064d1b9e23886e69e33082c934874308be4b2a308d4b50686025c7f79055186a184441f94cd19da3c62a69d43315ee50f67398cd9228146ee8dd8af29fdf025ca718feea7fb2c749d7c32d15dd) (ReplayFast.packedGroup 6 0x16fc00e8681165218ec6cf8df1089e289c85889c11c2e2b9a858c7a3201e17ec79f803d107e12d440e873ea0df538c42d8097109a3ccc81cd3cf117e488c856902d8d663ff61f888b09e67150c75dc7051a713a4e8078aec91cf21349e788bf2446239c83c86b31ff9069631e81a50d953a361948b229a6f0fbc1f8808491cf0fbca42451190b6025c28880d79196035c8f1461985ea3d8489e8e930161144675d8511156a28fc5928b1d16362c845918b291656487430c45119d1a53248168ebb1e66150c2888b4916fa4cec6eb85bf1a6e362457a8a1514323b5c68d89c11b3e167c363844f0f4e17eca7745118a86239c5bf8b4b286616fc6c48a15141e3b5c3818c4d194a41d466783d70a21239e4738329168d239e34088e6a05b3aec7998b5316b640e45ac4f3397262d445c686fd1e65343e3d38d0e9e672d845c2863b20ce362469c8a149d77216c04b884d279e22fc9118f330d6642b46888eba9e6722fc9e78ffd07e242b47998e8691cf239c1cb902d194d40e65ab8b4117da0e5c6f8902d8dd63742473c8e7168d3fd65b08b8520ce2e647bf863b05b63f62473ca47157a4d7a288c6810b7e18ec2a18d89142a286476b8d1b13823f2c6cf8c9521e6144447382c09fe73a1c00786dd20f2004c0088085226e4b844f6896b135653627e6c075027a187431184ed098617f41bf923f09953d265a98b5716822d7c5b08d230dd63622799c8bf279e3ff49ba83f11fd2003c83c801325c20b6c4f68a350a861f247ec4d138f4e43720e7c79b21b9025e04b8b8f0e0a025c0e78b9716764d045b58b5d0a863eda0e7c1cf012e2e6c0328b27171e2dac3828d1299e318ec62b8c7d19e2367a689cb5d17022cec68990f5172a18ec2a182e313e2497c4ca844f0ae602cc76d883f108652d439f87db2195344e5c78d5d05c62e2437e8b5d0a862e045ca863b13e227144ca85730166231c76d88411086344c588884317120c540f38da89a272d745c08b950c76150c17189f1132a15cc05987ab05aa432c68994d10a7619d47a44edb918e3b6c9118db3276a4eca76dc8c71162488c9da4d138a860b8c4f889950ae602cc92f844f132626f44d0899914de41342388af901be00f478384af033a14ac36441cf812e019459d81cf164e2dac5a68b9704264d048678a2116ba150c5c7833105c60ccc5888af9007a32fc7e18b88997f082c7f7824c839f025c5c78705039d303e1058fef007a0936128824d055208e20e7c09700ca2c9c0e78b950ebb22e498c8bcf04df4abc70141cf812e2d7459d8b4d170218ec64993c71429025e03280970cea073c13786fb106e20e476d8cbf16fe2d6c5b48d0b172216fc3ae8b93181e315c63e80551b3e37a45c3844f0f8e1e6c39f4c0f9442303a65fc1cf00ca1c14137c0970cea09bc5ad8b690a8632fc5c98b391f9a303a65fc6b10d66507436e426f84de2aaca628097197e2cc499b8b35167a505c59f8d13165e16fc3cd8751107e34d46544d13967e2cc45978b350b7e2cf499b905d1572290c5408675166e48743d380251be23bbc7a28ae90fee243458080e511e6088c3be9155134211d49144cbf812e2aac79986c10a4e146465f88d9298a19d46898b6f16ca2db47b587a7144220ac63e87c71bd1344ea628097197e19d42a18ff30f4e32fc799809715563d341fe86c10a4e146429188d90cea30d47a288711a4e20ac42182d3004a16f48f58d1309f20e0ca5d805c9e6732fc46c8aab298a025c33a8199031a10841c18f3316de2db499c952110f53cce04b86750a863ccc7f9cb830b7e29bc7c1c02515f53cce04b86750f4e236443885bd004a344e2a18d1314de2bca689c5430c7621ec50a8a0f14323b5c68d8c4d138237348268fd30d9603fc7c14cbf95562d8404b86752952225c5118d1b1a26009465f4d13812e19d45b094a9112e288c719895905c62d4c6898b590f363d144118cb70b3a0c9a689c67516c252a444b8a231c6625641718b530f4e3d1458288230efa0c9c2ce875895571e9c82a426f812e2c5c137821f0f523d12137c6b10d66507485641cf80ca073c5928b4b298a40b442688bf18c20cc458741cf8e0a025c33a8065039e2d6c5b48b391696150c1378aab172509be5ad8b7f16962ce404b8675109a2da41998d8715ee2e4445b8d12839f01940e78b1716622cbc59a85bf165a4cdc04b8675298a2cf4a0b8e1b15d2344486441cf80ca09bc0e74f0b9342387e62b8c7d1326387c5f04d878b7e18ec2a18c93142a286476b8d1b1262270464a8d9f1b9a43cc60b82eb05d247243658bc50352244c05f4c91aa1a326a4f2c331160d09be04b86751c1209bca628b2b163a51342a18c9084df19d44f287a71e6617ec436883f27a6306c78582e304de150c49889f1142a288c4ca88d1112e4d143e38d8717193c2e13785430e363edc5c2863b29ad2796a7893312a0241bc13748d1984a4ca443b41cf839e025c5a094af06623ccc58241cf9a2252ba032c8d100ca2d745c78b3b13ca073c382869d04262dac34e8b970d3e1a6c79786750a863fd451082cd1e021fa490f49e580ca2e3c382806516762d745b58543039e35745c095111729073e6c1806591a201940e789e50e0a2ce24f2c69b13ca3c2c34e86750e0a2e4c5a58b9127be44b444b8a2112be10d63db92e8839f2344032869d0d36)) (q (ReplayFast.packedGroup 6 0x93a6e5c07700ea04f403781df04d613b436a4a9b95362e4200ec7a718aa0072269c63b09a5304e3898c129ab751741bf42178b6a16c4077847f042e304c7c34d03906a20ac15682d69923196466e4c2f90f621e43e48dd6980f0b2c12744d3a4b6134a56acca71e4a225a17bc55f0b6216d417b84830eca239e3118ea50c39110625884411cd9204e1948812878b1b3c6638ca685ef157c2d885b508861d943114255852e0f2200ec85b012e0f1417b83c5003a216c04b825511b22b5458e82ed19fe0e8c9c188e706252b561e2801d004a4eba12ac3c5003a216c04b825519fe0e8c102820d0f361d4441f84a11da204fc3ed801b1423118c39f4255878a2c7412a901293cb442c6ca43c5878a007442d809705da0e8c18988d9270633fc4f288e790460dfc01280d89047284460a43c5803a357446c885b012e0f1442683e911ce507491188b1207240b47438675226e18ec70c802521910f164f2801d1aba3fa41e28b5b16fe2c945c38b910f922b521e2c01d1aba279442d8097180e0a0c5ab8b59160a2d84411877d0789301e6038b21004a547a603c5431fd22fb431d8c0716560b6c4f88995004a544a603c543004a30bc3f58c06985f2ad453e8b2b2a06268468d8c5718fa137a603cfd71be12fb6594802527492b5616d8fda93cb007442d809713ca33fc1d18205041a1e6c3a888d920aa20fc9c184a11da204fc3ed8d750e7e20ac2318073100d290631d8681112e2f446e649e5803a1e6c82a801d1ab60954a568fd50a861c6c2df89e50c76290452f8a9d15aa2c945c9934f05b6246c6f88eef0fe21fcc47f890d142a3b5c498905120ea43ea520c9e50b7e1e6c0128a4116562b9c34080e5009d290631d854305b6290437d89f1132a45048dd8afc948318ec2df854319e234d44d08a410d024002520cca91fa5095600e879b1ab63d1412a906893cb150c5c88b2926a20b6c3828933128e25a47c1404f809e329a3a6c623026e19ca00ec85b012e1d3400e82f7909a4f3c45f9223205a4b8200ec74d16862d945b48b5316de522c5208b6d003a2d9c17b925a803b1d345208b6d26722dbc5b48b4310b6025c00e82ed07aa30c45108c7d10f60e0c73389e49483531400e49759dae24c42b882e705ca29023a6c85b012e301c4ba874d16b2239ca218b608e9b25d400e94c5180e3fa442d80970e9a21349e788bf1a06488c816800f00223a1c36e80132942510489b89ab12d61f242df877d044618ec6488d8a8e9b25d4603801d298a216c04b82ed0bfe2fb43a68b4b170e30bc5c9474d8e9a53925f6cb992176436a52bc5bf16922e345c5933b21622bd24bacc07003a53147f4885b012e0bb46a48a5716b6292c5608b5716822d645b08bed16be1a046f887c91cbe288c510863f0c823b1c63e89e110f2466c8a9838312020c444ba81e711c21cba6a4c84d117e318252bcc07003a531452b8b4b170e2e4c5c88c2fa8664d3c533c7c92429295e00e94c50a86301c7f4885b012e0bb42ff874d14ae2a545668b4716fa2e145c183d50fd61f2444a8fe514420b9c1728c7d13c221dc43c8ea723361efc31286430706240425b8d992a2e23a42148ff28e9b150c7f485bf1b96444c533863b1fb6387c43b89a1137a288450a8a1721e63b1c76b890b192a3f2c6cf8dcd08a602cc049831503ce1cac3a68b5115c2543417288e9130630bc60187ed0fde2432617c4c10a1630ba533c5bf0a862d3c5338b9926a22a9469190bb20ba30dc5118a211dae346c4f08fcb0b3e1efc23a84c11a92260a889c5bf1b961f242df8543169e299c5cc935115ba2a946918c370f9a1f2c5118a21144e346c4e0859f239249223a6d1270e9a37c26e5c5431fd22df45c68b8b28ae18ec6e58df09923285450c8fdb1c66270417382e5263a32443ac50f585ce23a286ec63b29e1345e2a18d16a1b72e445a78b8b173238fc5894ff393ee01c4039806f1fe539063598e40a163150c31d8e1aa0df015c1068c0a9da347cc02e81370941301e768801d0f36216c04b8fef20de016c79988450e22301c234853b041647ac7c084a5007541be17691f323ea0c4c10680d909413cce3ed8ef89da3216c04b801d10c21f6c3cd91f11df1372e70f8a20980f47d43ed84691b9527d63d1926890c30bb48f991f506260834067805c8a231d1406e8740803b5334768885b012e21843f4801d0fd62e1442693cf117e2fec91186b3226d007642d809710c2007468187eb16a1007642d80970a22218400e94e30a8627d4799863b180e40e2799c84d0fd24f3c45f8bfb24461acc74349f5a9c621844fa94f921d61a0431d92131b1127d62888861003a42ec5cc486190b6025c4fa8a2310c22d1c6f88b511a0721349e788bf244634dc04286b3116121864fa8a231a06216c04b8861170a213486d4ebba27a09aa681c32910b6025c81c832913ea288c6548b2a93eb538c2a189f51d762c624facd1b1dae538c2a1851110b6025c858877920de3ccc5908b2b0b7e00747658b2901be18ec6f88dcd1a6a02cc42288470e221c4c68189f49e673ccca7150dba79e22fc911902d226d432642693cf117e488c81691caa073213481c50b19c66538c2a18511216243241948b2116562bfc2df879b003a2ca431d8df11a6a1bec6d750c990b6025c4268329207142c676b94e30a2241bc1948b211656) (ReplayFast.packedGroup 6 0x1ac43598012a1c3003c0098034a1a706fc0b181670b113f362f9886c9c970eec1f9806b1c9509b62ac826c9f27031c2c54ba38be615648ff80d328c217cc5d180dd10d909b613685889f1b2bac19b8b02999b1ac46664e4187d63e4a6ffc78f13ed379e42790d29b3b492422192ae93f74b6453b48b796622cbc99b896915d103de8bc8b4080a7487c427801b13f601dc35983f1027a40b47c68053116e2fd450282f326960dec2af90fb075a2afc07b4a05827a0fc4359807500ee3904370856505da187487d85fd1bcd27ee00d921f109e1e3c45f93cf244627de3fc928293db201403884811c411866a3481be8b530fbc91d40d7900612243b6401ba43e006c30c87150e2e035c09e81991809035e90f878f109e30d476f80d7243e1e3c30c8717108e006c33a884f13da04fc6ff80790ffa3d342d4866d00d636724f6c70f0e2e1c544fd89f7141627b450289fd0c76299a76fd21f1c231e3c4278e108b5316a44364ebba6fa1f12261cbcf098537fe1fd86e09b3b0abc6774619a43e213c30c8d1d8f1e30d2602c07500de0bd43704c018586004247dcc1506fd186600d8675243e213c3c780d70a46186400a801905e60b0c008869f0d5e04f40cc8f6107024c641c181d503b61fa43b9847111f6150476f8c0116c22dbc5c2934917323fd467889a10b3d30064498a2118fa284c61788790f8e40f2509d3a5234523ee90f8c050986106c6ff46db87aa2d3a30cd21f109e1e3c6e58c0501ae006c36d80750d3e04f430c93af11f6110c85b85fd098609ac03d48fba43e006c36d813d03321abc06b884f0f1e372c60286190d3e148c33a876d271e1fa431084b720624e0c7fa8893144231f44f089b922a630bc269939d168e300459046db909e1e3c2918d290db64ebc007849519dd1b6e427878f0a46005c00988fb0ffa0aa446b86db1065148e29185270ed927be263862091f71b0497892ae8c33065c0cc86188dc33aec1c042a9855a0aa43b746db8db61b844334495855e0acc3b741c38f2a487a036cb612a262dba00dd21f0f2a487c4278e11243e213c3c780d700da211438b801b027e2f6c0c986230bfa01e426288fa8037211499c801a832704fc24a8bda80db487c3c7884f03260b0c0e1807700d9070e90f884f0f1e064c16182f301ae070c1e58d2907ce04f47e685410abe3474509847121c24ecc4f791f30756449c29d82d71b3a3d263b4882e9b3b0e0c427876f0fd23d2455f8b6116de2e149a48b99171a2bf431d86ff01ca387c6ce49ef85e627bc1bf53b39e6648fc102867302d64f02870c01503fa3b7a509c2f30f1e213c3b68a130ee61fa40e981db06fe0e0c1d68c0b053a3d2644a8a2118fa30bc9e94d1d8326070c06b82f3243e213c3c78d2907ce3f342af8541027a0f2c87d837f03aa076c3b9876f08e21fa48708ff51e9222545108c7d1a3a4e9426994e2a74b3ffc5af4d1d9fea468c2698d1d168143863c790e11016404287dc4c30892106e02c841a9fff2e0c2df8b6c9e93144c5a34193a43e1e3c4278dcb03261fec924876d0c461224a3c419381ae070c90f884f0f1e34a41f38195027a0f2c6028fcd1b4a188c30e82d905ea12dc312806f08861db463387e91e924e0c0c98ff596562e3437f8ff48327225487d8fff03254e0e3c7884f0e7e202c43448fb8ce609ac0b68762892b125447d4fcda43e30147e64dcb8aca159c9d74d29a55e01ac5fe876e83bf1efc9be88948387487c427878f01ae2fd40e1855f267226dc9c18dcb03bd070e06b8bf5243e1e3c427801b1a52070a036c7fb00d9468e9a88b8316da2d3c75f859e80371c5438b870f13ee27ec5058039003600ec4fe89ed0c761a048d1866c8387487c3c7884f186a070a6e5c0d717ea487c3c7884f275e15949d285fd1b96120495741c381ae2fd490f878f109e077c17982c3002204f489e837b070207540e1805902da11220e1cedf079103de07b81c303353b7e6878ede83bf035c5fa921f0f1e213c9d78565274a4e3c22181df0c461ff409b876f0ce60aa427d84f3105d4ebe01c803b0ee54e9630d861d027a4abc221803aa71f035c2fe921f0f1e213c3b9876d00721ff46f1856504d604f460284c306f94e0e179934a976712245d94c0585da30129afc01300223f5299cc7150e2e3f520c9cb5916ce2df499d8a5b15322c8c48d819294af2d6452b8b7ca6530b6c5914f499e922c6a927c481249d4c663b7823103b64e3c94151fda9ba2c6268ecb5316ae2d843408d1d23f94b2e5ac8b67171a4cec86b52af8ee6378c3b652498a4214743b6523f8c3e112427592caa4532134a6043738c4604fc1b9912d109537be3d68deea44b235c3d494f4a2070bcc881837907020a3c912521f9a260072005c8d7001547d63a0873f040a08342348ed0a3e31c143e051cd9446346c4b451bb8e221c4c03851799686310c575512d8e221c4c0394cef85ea33ba207c5370d3620cc169840f1d561bd2893d1f306da012c277861e86ef0ddc44b511fa15a510419e8084a2270b5c142828f06f143ee5a18b1d16ce30045b64eb99f1e3ae430e50db908247b430e50c9851609541bf4f8f97b609a41328f8f00e141a619991ca858b0b14a2a5039a0261cfc277805ca0271d0c14a873ea003087c4e14ff394b62a645688bc89fab00ec01b85ba9e8b23646304ea58472))) (q (q (ReplayFast.packedGroup 6 0x4f1c09d818700de22d42bf82ef04020dac1448316913f156422e933911ce160c328927f0caa06fc74e8e01208249ac16384a3105d161e8eb80dd26ba4e4a28ec3351e5d098e06e855928c6098a098c2ed1f1e32b41658a4d273647ca06ec0a923ae2b5c9c7855901ba11ac23381311e36231c136834d0c36188c32a927f05a6354c9f9881b1b4a10921a6c8c7173a271c29a8d5310560b4c3f3426d918e119c2ac92a107d2469c30d927f04ab0b4c20f413184c604c406e857d0caa09b467a845d0152475c56b8559245600f41a680770a6a0954a4b84b2869b1564473933904aa061c820426d81ba117405491d70ab209b45ce88010ffe188c0c9813d1f4509b606e846723ae02a456b81310caa49fc2c1826d0a3a09541a6451da71e156417b83ef1daa414c0c780fb05ea4324a3c42f797ea36c407d4131815203748eb8ad70ab2186c4e3851d0a6a0d342f885870965037605491d715ae4e3c2ac80dd05ee470446387190ff21ffc09886250caa49fc32882d31c020fb4458883f10aa404c56b951b151e22aca35889f132f217c9ad832f2469227e5008a0918fa270443b887b1c6e1f1c1c188351eb2108a098c5590c3a04c40c894908e33231c2ac94892922195493f865105a6354c7004613a822380220dd48b0c450bde05491c1118e0fa4a3b927f05a60e9420f426d827a0fc48f688b484d321542eb82f684ab06fc2f88116826b17c489840dd81523c6c8e040a9a3ae2b5c35886b301ba003c4008269206202a417880cd026a49fc12a82c724d6231c4164255a3ae09549c9413588ce42d46cc826d026a01741638e531f49095606e80a905e24e3c13484670d621acc007855928c6184c93b40a98d621acc06e800f1002475c56b825524fe0b1ca4991d72726095432a915d01ba005435886b3001e005c93f82c704d2160c2be846b10021ab48eb8ad70ab2106c38c81170152212c44f89971065106e91582c7045e106c3368295093f1244417441b845e00f4125425584d240c423386b10d660374007880123ae2b5c85a8255026a0174163841b118e20cc24f826c95af1e44055441b8d621acc06e800f04d2119c85a813500ba0b1c08f825523ae4e3c818880115ae09b47d287c723fa4ae45938b3b172a0f3497d426981ba1ab42ac826905e24e24066935d0c2a3e1405842698d621acc06e800f1002475c2ac82690caa49fc163841b273a231c1f580ab105a012c2118f931f29161e01e922a883703748eb85591f264e4a134c6b10d6603740078801002e475c2ac825504d24e7446382cd01563d1c265947e84d3475c2ac80dd0b0e4e4a12ac017271e04fc6cc82f507de0dec265853b09de3e4420d40dd8d661ac4356938f23ae09a4227846b08ba03746d980691d0e004469e94a100761dec4fb86dc81bb09a4233845d04aa1acc35886ad23ae200403882ef298e33d47be865524fe0b1c100926b27460374417915d1c56128c82093929efb1ac4359846708ba01c4a638cf505de506485a426984aa09a435886b326ba472c8eb833b1b6527de3fc93008c270fbca60426984aa41cc359935d037a09a4463840d859a0fac212426984aa4d74131d1d72725095635986b10d5a4e3c8eb8613089e11ac12a8db31d0e34f4a5087790ef627dc36e42558c2611748eb86ad100201c412a865524fe160c131826907d64fc480f4269a2ba46c49c942559002184c818846708d64e3c8eb8255273a231c16683eb015620cc457882d093e210c3f392bf04d9095630990b5023e1174038846b23ae4e3c12a826925722cec5ca934b27bd09a68eb88010d624e3c1f78269220608ac20642558c2642d422e80710d5a095467a8f7d02b646c62f88e2b022d09562f888010d661ac4356938f289a04dc12a83c922ba0374163882f132f128c90146138d661ac48eb86131b6643ec00890e1007642b41a289dd0f5612c42f894ca8c2720048eb8559132e49fc30982c7236202ac8e09493918e0fac416804b083d46c6a4991b0a383475c5f451b198f6350c1188070932f475c2ac85852382265c2f8834d118e0b341f591b09ca70a5c14a8e52a4d7012c9354f938be23e4a95ac7a5256948be197922ea9af1e2c3879012a917147422188e682830164263806f028151de2ac9477291547a610291e8995b3e3c65654d3907e22c2a68c3f1027a44f2a66c2850839532e1a391caa9931c3c7145417a82e2ce2606c9e123e123864708c0d22e5531e8f9944ca9830bb445454bb88863e02271c4e309ba1b1aa56c6ff1715524e38a871700e1161e0638586a38315642c291c1132d522e2ac861d2166265a997c707265d44262f69108a90b0b4410382509be714ac6f95479827e064ca6586230a2a20bc142828f0ec551866c58b868263231c9c785590c3a22cc3ff881b292204c4a074fa380223e8aa2ec9ff1bd951561688251052a20baa26c2f3002209a49ba8378a82f2c941c88b90a81f1084a078424a82304ec47354078eca16ea9efd2f916994f1e429807723454ece38a871700dd4e764638e40a71f22e46bd4bb38e2a2ecc00940d790a61c5406b5383835a10729bed3fb1e5d4d2e5c487c917294ce692984cb11ce01647ba5319845e19b296cc2ed27820eac143837ea34722d40c888e70c46110c7105179900653fa7e8c84d117e3f428a9c7f917f5449e8699202a1f7) (ReplayFast.packedGroup 6 0x22d441f884102620bdc404873f138e13dc3a6480999da1f6c09b90da85ef01e475c861b026e271c81c4131805a3c6c09881f7a4ae1dec962413190be280463e802d1e3604c45a38b4f24b62d22098c54310be27fc68a8fe9140231f43968a0717ca30ec50489c107de00b440088b510863c6c14d80a90bfe04c444f8ea703ee18ec92d868310f621dc1cc87cf1fe507de566880916f904c62a1885f13fe34545038be518764fdc5008c57192a32f41f7802d100222d4420807505ee2fd414d8add17062e2c35888ef175e24244c781f71652230c312838d0c363fb40988b129187217c5008cbd1716378456e8c57192a28244e08dcd016614b4368819d034e06a46d58afb1fda3c1c58941f79bc207dca878bc68e5b1cb45c84777805a02a436bcf1b04c51ace605820900b91ac634191048d5b02a4170802d10a648ec2d4880507d60ad41558dad0d5a2e045ae8b3b17122e549a585430dfe18ec82246ada57248c4a014387940227fc63e9499295a41f2170c02d0512200405588b905c245d4155882d19223bc2170c801117222ca144c02d1d7903fe1c38bc681bb005c38a87770aca110c7d3402d81521ac435980dd005a37fc90f408f8f121c3c957402d8d661ac406e801121f6003c89b86ad25c202a433a8db3051203fc7438a350dba02a483c85bf0022003c01d803500d20cd404280ab05c25284016885f0efe0cbca2090ad05aa3142016c5bf12d600b450089ff18ae367c6e68d15182e023c36b486590be1dfc19794411e3a42b236bc5bf0a8628045048c571f8a27046cf82e509c63f72170c5bf0a861dec6f689511412113c4e09021095d03fe06e80fe8513037435886b3002243ec007803b00d227da07fc6b30d6243ec00780111b660cd404291ab10c9037605480dd01fe487c4618e4081ff03fc06e83eb1aba200446382cd01563d1c4168231883e109495092bd052e05941e340ffa73a0376054880101ba487c42693d9117e1e3c15a82ab198619b424c8d6281bb1ab4054823101ba025c13682310d5a02a406e809701562e6c33a828905c2098c07f927924ae37b43bf8613866a2d2458182cb0416094401e92b881ff28044ff8a09196625e463e8d1513822a6c88a904908ea11dc62b8c95006631f42a1829b0e0a264c04c861320fa18ec6cf86cb10f6138c36b81531b9a05d407f892c8daf18ec8e4950d12120e646d54613968e2cd45c1948111a20ba4753864313690b8605482310d5a03745cf8096858718eca13428984621ab405480dd012e07b63ae8b9e81bb1ab411880ab01522e6c14d867501ba07b45508ad917022dac5a68b8f16ba2e54382863b0a860a2459382c31712496c50a8a191dae346c4e08fcb21ae1b1ca868477177d0a2631d8b8f16d62b645508a631b12285450c8d1b2096270414490d683db02a406e83ef046202ac3568b9b0bfe07b45b48ac516862db43828341163a0bb416182e116cd07b605480dd07de1ab411880ab17361acc33a85ff173e0bb430982c30dae07b493c928d05964ae407d803d2462521412882af04563b441bc8059061a457a0f6c3ef05da1b5c2a18fe9053628044ff8a09197a315c63e8d151382325486b911521e641240f6872d08ee227e8248c7d18ae0aec5a48b7d1bae3a9c6cf887b2a1a138c1cc8ff28e5b342ca3041ed9fd20a6c5a78b9117062e2c8e4877b1bc21dec23b80e701d22ebc64d8bc70f9a07b236bcac126d22d6c5af8b5905c337b415d8a008587184c35986b123763ccc83794c71da10aee3bd8808851311d423b82e105be326c5e2950d0346261c31c909081bb0fbc06e92948463200435986b110a60a243878ac3046248aa144c85301521ab45cd867505761d7456b82c313da184c36b872d17122d9c5a4854306960a22396cb9b0dae0be43968b8116d62d345ca8b3b0dfe361a396c2f910a6200444f872c92f328044ff8c7d1a2a435ca43472d8e5a11c47c486fb12f2526450a8cb310be1e045858b032526361c5804979a05e4bb49b1489f827611c4396c26d21ae268438ccc7d2932519a36bc26316b9184e40083ef027e33bc73482a723e614ec417804b09de36622c3cc7f29490aee56b922b10a60b0c165822f25e62004506821505760a54452882c86d72cd42df8b30869b2afca5741ed83da23d2144c80510a62c3459b822f02761dbc23886fb273109b619a8b4284d302a4131c335168108c63878dad0f1608c4957938b09024c2a0c3c97908f1054637f945a82771e6498c40dd979e185436b40a9a58e4e3c8eb855915ae02a406e813b1e36231c0a8846b08ba119c13692bd069a186c311865524fe0b4c6a9861310364f0c2114151815204ec4638f1b01ba475c56b855920e64d740a8927f0ca20b4c1da8d53030e38041f6841e830f0ed417683e929a246bc2114151815204ec46380dd26ba09a48398f1b23ae2b5c2ac861b0c3a35fc0c3871902a21fe413192bd1759098e29d84ef28e620d425782d5007d061e9ae88c71e360fa41d1813d19fa4b8c45984230e5a00fc3ff88191ce904ee8eb93930152037413186510b0e160c9f1857d0ab204ec5ce88010ffe188c929881b152d04ee05480dd04c649fc32885870b064f8c8eb8ad7027614d41dd88b5108649aca5b882e827702a406e826324fe19442c3845d0b064f8c8eb8ad70ab2239c44f80751b4a)) (q (ReplayFast.packedGroup 6 0x23443bb943116160b8c31d89f11fb6497c4ca8a0f0f8e113c519887b0e7e02cc6a348d186760cbc7d88ae7110b0b54411d2310e5b37e40e982388d070cbc19c8b250eee2c3a0bac54307fe28044ff8a0918ae31f44f086831a2a270464a8d9f0c76513c0bc8a3310ee21ec3e787d102aa2f1c0248989130a1cb43828fc50cfe05d416d9173175e4a2c12e87ef0f891cb6a0b877727dd1ab67f4872d10361ab4500481b918e217c94682d50ef6354c19d94a115ea20261f6951a8e5b3fa459c94d50e591ab663e86ad1326496ca4d471997221c1483e89ff06720cbc6f68b1316521ddc5c546d7a96a03740548b5f16b64da436b8b590e324dac3bbc2d518a23fbc11c471981523c3a36bc0a9165e0b8c46380dd005a1f246f68a01067231f44c98b0510ee21e42a082d50c4a0e0c30d861d18ca355440d42f7821a037401683e905ee231c45888b310821ffc1d892e085ef02a40168b9b03da04341c382f707d2037436b80ab118e22c4459883f10821ffc3bb871910121cfa38cc3e9118e22cc3f488b11086210438c83a306f2208c67f47778152271c311861b026e3a6a38cc5431fd2265c50089931ece4ca236bc3e901ba00b446388b1116621043ff8e87076304f486d88e7098e188a1c3c10d005a09a642987f9118e22b2086c0a917360ec40868b5d005a03740f68b8116d62d343bb89a1171e19fc382809713a226f45ca863b15b22a8453185ff0e322c9c442871b070e285476b8ddb089e02ac134906f0e7e1d0c3ed86d684d302a4422826924dd0e1e31d887b10ee3a9c1c383990f9e54245e389db06621e12442c705172a150c31d8aa114c62e2403e925b0fde285450b8ed712ea242c6ed898322e6300a38ccd8905b6412c50a43b1805a02a45cd81ed021a2e045b58b4d172a2d7431d888507960ec417c871916760e2c6498a15141e3b5c4ae8dcd1542298c19982e306c20d7c828814b0122097c7f14719805a07b444280a9173604345b58b81169a2d745ca863b01ba1ddc4d0854307e23cbc38c8b8924b61bfc1998331142a283c4f88af916223b5c18e87931bb6168c22784710a6a48b2442c8530ff222d21d8c10d07611dde5ca80a916ba18ec62b8c7d1b9a376c6c4887b10ee324c059844f164e0e0c3e3934b16760bb418b8885040a0834797939f094a532493780ab0e7d092e5bf8ded16f907d638b8a76821b02a40f6824b015607d41368b9b04c6150c3bb925728ce1c1419a8b47165a18ec08682e30f8e497ca829403089e227e1058746910b04f41f8837a84d31c4ca4f41f581522e6c0f6824b015609a444280dd005a2e7c95c94031fde32fc1769269140a4384430883f108a13140fa4885a4ae0cd45a38b4f1692496c63f8dec8f0304dc254438790f621dca8683992149092e05481ed173603740168853049645e413687f9116a0fcc8b0826328ce1e04500838718fa1e1c3878cf1247e1894a40478190a6217c3bc91a3108a372c3b7822d2805092e1368853005a1fe445a83f103da03741348885253e03743fc8853005a22d41f887792506092c06e87f910a600b445a83f10ef24a0c19a8b4716920cec92d878115d62854581803d1dae121429a84af089e367a125c77910a600b4054902f0676092c57d939f007a121429a8ea1095d22160548b9b03da09a442f8a0118ae325463e8353066a2d1c5a78abd0c7621ec519887702aa1f3c6c1928a8e331fe4429929e83db35740f64289917a0fa41d488b11112210c95f8bcf011105d6296817483eb212c38c862283db0a2405481ed03ea025a3a6d02d27a91c6609f912c8cff11dc33f468396fe1c143564175941227044ff8d150d0644540ba86ce82f300cc0178179151919fe33f90d68d5b2d944cd8b3487ef00cc01788851519054697089c3294242b42a1815085c30cd469b424b8e2e08b41fb413190064df206ec0a901ba487c402802d17f504365a782e31fb62d0a06ec1310496361476d824b169a02a41708b5d17022e5431d802d0262361435683ef1676324c507895d07162dac1e582e306c20ccc08f8af90abe188c1f782b505722d3403a807911ce522c06e88e30b6252d4198810d1c962c42356c8011169184e00b92ee89472cbc2e58b3484970b84356813100f200b44da896b1e36227ca5a92570e32184c356802d113e52d440080a902620b844da8db105563c6c1e582632762280463e82b50e32519c46887c7105e257c2af82e306721d345a38b030c76509c10587470946092a3a6c38b20c11c66016807912d6495c3a680a90e32280244fc02d02621ab44da88011b620ad403c88550abe01d444f49b59e3609b24bcc207062d25ae42a855f0b7a4d5c2da847f2671227e06e9339090e238a356c131005a0fbc4008f1b1b6209b217bc28326d504c614d802d015216445cd82e10d5a04c45c08b8f012e2d741f7880101563c6c45a8b4d107e210403e88090e820bdc194873f0bfa2c9c27b86d7840a3b4203ecb950e0a150c31d8ad91542298c5c4934b24b63f6c50a82e705ca346c4ba86b1121a326c03e41318b221ab40548b9b005a04c4a5a889f0dae150c78d925712d63724309c71b10be1dfc3098b9e92d73c6c9d848c3866a2d1a44fc6ad005a04c42c880a905c22e6c78d8777870e495c3a6cded258904c62c886ad01520b845cd8079005a0fbc3bb88010156) (ReplayFast.packedGroup 6 0x1b5c08c85e50dba08e403c82b710b200b435d88b28dbb210c8658315047e523420c87671e8d1b5e01e810b0dae08bc3b580690a5e12ca36bc2390d630adc7a3448f891e1ab600b80fa8b5700f48b281131df616ac2fb8859047200b403c86bb1e3501f65ae8b8f16d601f45c0469d807a00dca598f07082a093a34bc53b095d1a0e07681ad1e0d17f63878e848993170450089ff1412315c68a89c11dc24c34363844f231512a628d85270ded1296049815517850b5e3d085ef24cd0a9e16b82a705560de2224c54516f5103e1dc88cf11110db652c921e869f121c95742f78f5a3c6215dd4e1119e3bcc72a921e85131b142c88b7b1f5a18ac70d426d9ee61baca1341ed8e1e3d8a0e1d0670d622dba0adc33b15ed0546172843081531c3c3c6926910864aba028cb430b822d02016c02d00a2230402880a9038504c62998ba881bb1e3489d4051805a1a74028826d199a056a032c25323e1014602884a5005a1a74797826d00ca0d3c7ad406580a21294797826d02a22cec17180a916ba00b45b58543051252d45c780650e0a3f1459389d101ba2d3476d93b50362522441f8ca10fd22c446d7877d171214fc799906f292a017206ec051094a3cbc136802d0d3a0ccc0988af880a300b434e826d01ba3334a5a80510ffe103c459405180a200b434e826d293a037613684a5005a1a7406e855f10aa3d6c1a781ec81bb09b4252802d066a03749708b4307da06c419c8ca1160d03760288289094a09b419a80dc8327082460540dd815200b434e94b50326210406e8843107e0aec1f681b12912109440c82d310610376016869d0026004406e42bb965a2d045a582e30a8617047e28b9f280628049348ded1691064e4588193268601a400890e10672316ca20419383260212144c02d10a61a7413687f91159064e0c58d4d257104c60d78d4c80a309b4252802d0d3a0544028855f10aa3d6c0988d9080a31294136819305ee0cd425280a904da064c0a886dd25c241e404285c101560144500886510350146136802d0d3a0cd42528151010a0fa445987e91162210441f80510152064c009800f002202ac34b89ab20f24b842a186dd0e0a17fc63e89e11f8a0aec14482db29421f1c8fa90ac85ef00b434e815b815614dc91187ff105620cc42082911d561bd430d861d02b612a2170c7cf0fa22402144c02d0d3a3fea0c9c151005a1a744298ccd1162004c007801107d23e82028c4a5005a1a740c980510abe21547ad8d91069e04c60f68bfd0a424f9c47186230bc21d92028c4a5032601440548131051252d4a53871928cd0a26252819300a204c4016869d01560544743853724461ffc419882b10820a44755861b0f0218720a8c02d0d3a0fc409e902d21b62104325861c826300b434e8853199a45dc4584051894a00b434e93650c9a0bdc45884c917fa014447194230a423b52028c4c905ee129401680a902620a2402891b70eba1b7483c92e1294205442e0945c851300b434e82f711620a24170802d0d3a0bdc458864d26ca14843b0836d139504c6264802d0c9a129434e8ccd0262003c4e591bd0c3e2fc422444c9805a1a7417b88b10c9a06449bb8bf1270104c6016869d05ee4d94252902d051204c2261c94313065142252c02d0d3a09b425294b5100222cc1558efe894b214c40288ac85ef2104016869d0c9a3bc2136c8c50059064e01688c91176519a04bc2630b8209b2016c02d012e02a48a9921e8283157c6f340dd801e239c7d3800f0282132a04bc19305ee025c42a802d01ba3b6c35640dd812e03740c98f2f10aa129447180f115f23b6ca3a44a583260bdc59d82e3012e00b45c080a916ba12945ca863b10aa157c76d8b4d19260e2c1e68a0f12ba0d8408f841a894b0bdc04b802d094a49546c888bd0d5912960c9802d012e215406e8f2f069e22c445e8b4d10aa157c134939085ef064c252809710aa157c0168edb05ee01dc241861309850bde0c980970abe037401680a905ee3cba252c193012e215406e802d11721d321b9c13d11cd07763ee882e832700b404b819303ba49546c888c70d590776341819300ee025c42a855f005a1b5c2fe809703ba1a0c0c983730ffe36c21b9c8550abe00b41b98c13099212923b1c70f0f0e1db22fec3e917ea4962261c4a5002a49620eec097005a157c42a86d703ba064c03b8dc483bb02a404b855f0d0600b4750819300ee037489a848d10062ecc1f481dd094b037401680a900e62f6c2fe826b094a130c3b146d7812e120c0c946ada4aa3c42341c193012e21540168bea8b0f51f457685cb15e50ec61168a6c84d303c482f4193812e00b406e855f10aa07b41a788b1118e09a4016809701ba157c42a81ed069e22c4463819308fe4ce42da85e525710e1e625885e869f157c0ca81910836238a134d2a318cd07b6007935e8327025c42a855f01ba00b4054819304d222c40f688c726be0bde09e8a050032239a134c85507e24dd40098fd483db00b404b885522fd05d609781c706c904360ed8232812f02a4016810d02ea07b4134809683db05d408680dd005a0fa476d88c7108222cc3ff83b11e5d05d61c3810d015207b45cd80dd296a05d41978b1d05ee1ddc1a742f796d22d9c2c3881a82eb0e1c17b94b503da04340548b9b01ba17fc36b85430e321ab40ba885f0d061dfc34187050a86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c3c7906f09361e3c387884f275e0bc44fa80a5015f40cc3b140a591ae232c3c7870f109e4ebc55182f11096159c334834f117e02bc0528541186a11c424e8abf038205bc1d6824f1f5a1c3c99894af09922e645a88b8516de0a2457e44c9942634d47b9449d8f1e1c3c42793af05e227d403a8233109e1c3c3c7876f10161cfc2498d72893733b477c805c811f213c3b187fb011d0d3e3c7870f109e4ebc4db849b069e1c3c17889f500ea08ca24dc78f0e1e213c619448f8d461bba222ca15135e3dac5238abd0c56152c3048607088721dc43d84db029a4a2a220cbb914c2225220ac62523cd102e9d5805c859303942e3917a849f126c5bc8b830c4e2d7a11cc6a1259d085616f82138e1a264a084c4711c3903b622192490995030e01e880500720b5498d8df9045a01a40d680ed0186015c14982092132109c919819507ce0fb446988dd0b7a17c42f281130166036c92681090ed21264a2a4109802e19cc257852b07964efc7fa8fad112e288c5108a271dae31f44e0810916be041c5c141098936523a061c03d00720b5498d8df9045a03b40d6805d042a030ca59848108be12bc084951b084e06540b48112821320742fe40c381861a0a076c05900b614ec10a846919da3d242574039807a03b416480390f3220148e7823900ba0b5498d8df9015201a40d68113018a042424094b2815314ec3c087fb0ec100e601c83b9059202a42f885f705aa1eac6ae8cdd28ca4754279866a8073084c059803905e21eac16a9231082a0c4a01cc7ab0071092e5af8b6d16f2189c6694039842602cc01e824f03fa00e462d407d88b6004c23e852e807300e405485fb0bee03b410980b31e0e06b4205824f047e11040ce82c90d3a00f43ae85f10bca16f4411829b056e3d34084853b105e111422187c709f6186c03e8fad0992126c43b8a15143232cc4e086cb0495110605485e50bee208c03c82b7056a0b3c45a4415842602cc127823f01da3c1c164869d08321ac4411424f81da3c1c18c84151bf1093616a9230842702a42f285f10bee17ec2de803d042611c424e84990eba0b549188219049a231c70a8822849b09345b58b69049e2d9a126c24d16ba2e545c093410c76345a126c24d16b22d6c127c77b1bda312466a424d8a860934127824b0a86093c22089a118ae15cca19863b0ef62e2a220d2cb21ae37b43408b92849f28044ff8c571a2a15cc965877b2865093642f8a01140e27fc62b8be51a2a15cc9658cd52865084e164824f042601e412642c981da033c0d98f06849f01d4126c7ab1109091e396824e842700f410980c5001e1a7416487ab049e378c29d876684271eac01e8247021300f4a42805d007a0b5429d9231095e116c01c40a981da00f408c810919b603140d682130882091c247824d09e2093422080ed19b606b401e811901a61e640548805002639b2278c7ab228a12c4278948500b909363d580ed19b600f408c80c50212084c22081ad048e123c01d8481228a0934103851b8a760172247c5b308fe0bfa220c0ed007a046406287ab007a0b5429a824f1bf212cc0e9847d0071084e01e82130f563ea2109c0ed19b606b401e8119018a353c1678247278a00f40768cdb035a091c6a782cf0232031408482130881091e0fe82470021110601e80ed023203140698775007248f43d586111cd9084e16780190ac21dd499285b710aa214435f8213049a4c5ca3742cf8d7600b43604239840e0b3c3d58df88213033c0d98efa81db1eac076410781f61d342b940fb8a8a150c5b140ed81da042401e80fb00ee03c40d686110afe041c00c8e80820f042407d81ad1df603b401e8195049a0c3467e40fb81da042401e81070dae110476a848301f6005411c8c5a8883042436b840b01da00f41648df9049e07f424780ef08fe16b42d78fd4820f03b4084803d01a60314067810708de42bc22084b108fe03ea237c01903fa3fbc698801101f6120c7364441a15e116c95e805d059e1c62076c109007a1e648e7880501da3b5424286d7096612c406980c5215e146c22f8441199603ea076c799007a473c08480ed032a06b40378efb0902033c25984b109e2042e95e909900b9042601e85ab0f32473c084807702164af43bb8696821300f42d58799100a04242f285f11daa20643cc88051daa12143b580fb002e11bc29a84ae903316ac3cc803d0eee1e02402c22f0592093a34bc0ed00de120434b410b821216ac3cc840b007a473c08583190dba3b54076819500de4b6c20e8481047e1dca3c0c4850a5f14bc2574777821216ac3cc803d239e116c27c80370d060b549738fa48ed746cc2348e8e8ecf12bc3b0c4f9105d13265c88b8b172a2d7c5b68b8316f237b4313867709911d763d286108b57042c01e82d50f5648c46fc81d30e324af401e87ab0a7616ac0fe84af09f20b54417824f056e08e23a6c49b0c4e2de238ccea50dbb01e403a82c9049e01ac20e46d7807a3bec25984b1036613c434ed2bd260601722d5c03d0b5603bc241847f01e200dc6998ed48b5700f416a824f1bf2074c247c23900f201d4247440b807a316c421831503fa5234865883f108200f411f840b1df616ac11787670ed64c5c34e868300d214bc25784f91f4916ae421831503fa16ac03a82388817210c18a823f03fa5234865803d037206b420584191e7e) (q (ReplayFast.packedGroup 6 0x3c28e41bf8abe3d9a047c00f10323cba034cff9007724b436540358a7e1eac259401385aa1eac7804011a30e1a2c6d0400f8026004400780350dc6238a01ac0110026003c01d803505fe1e9c40e8085059e023c2f784b100d226c42ac90d3276e004c008800f006a3b542c1904120d101a60098011001e023c3d38035007617bc258846b05fe44dc40e808523ae4bac259852b25c201a40df8ab71446289c68d89c1059227548d291cb13fa189453288cb23c64002047d2e10022004c007803b006a0bfc40e8085226e06fc5058543011e17ec8e588d125d600b456586271131023e0088013001e282c01d803505fe44dc3d3881d010a06fc73684b3011e14ac90f8ee315964bac3138ab3156d01a63d380110026003c01d803500d2230447192e111b6472c2fd8f3f1bde20a425948e38f4e0044009800f007600d417f8ed500d230742f1921f0b663b8c35f48db8022004c00788c1141600ec01a82ff226e207404288d11a924baa468c0e51d7e3b2a460c0110026003c01d803505fe44dc3d3881d010a06fc2f791d70dc612cc97592e10a560f5434088b5239606a46518eb6916b1e9c488884f048d1b8e42886e2913319dc70d48858a8a38c455b481d95562072435c7a7186920763d3806900260044007803510d620748568c3510a24b84421883f11b221c497591ab1d0e09bc01d82ff004a17bc89b91cb141627ec90f80fb1f5e25a467889a090d71ea462d48658bde3b4a40ec32b28811b8e2ec886485ff17d437141bf837e20748e58025103506fe40e91cb10360bfc2de80130022003c01a8ed5023604640698163037e489488f481d801e004400985bd10360bfc43592e1007600d42e3881c90d72144432c5571f0d20c616b8a7085ff206c2de80110026003c01d803514160bfc97085bf103b44dc371c7a7228d0bfe00985bd001e004440d88511f0e157c17f886b0dc61afc73d808518ee0cc4a2046e3903616f40098011001e00d476a88db0dc6021408d906890373cbc9fd80110026003c19c89dd10330cec19791cb007242b2402c7d91c051dde2a690be848f17cc01e8c711e7e2104893807700ea451441482468eeb177424385b288df179401e80f101de11bc01d476b96c218ec5cc403781e203bc60080368b5f215c2d78197255d1da629192af032e4c92033c06711251d9e427870f206640223b0c03f09691d761aa906d01e24b9a39ec8431082035439e474d87721f6446988888e5b13dc18b93550b0619aa0ddc6ef0dee059c0dd471d8a4a12ca38cc0b301a615cc5b046b1974a162234bc4bd0fda1efa180c55b08ca16340258744842b2b240168ae0800731f462b85451bee21dc2b8827f02aa13946d588ed009224644bb8003017e0c0485f82148007000c0498e22842b315c83a82151789111627b866e87f3015c337426f9d62178c13740ff871203fa137cabf04de1e3c4278c3529e509be3c7884f186a38447e8826f0d2e1a04a7e434f973219ec5bc426f814a38ec539878f109e3ac42de826f1c2230d4222834f16ae2d045af8b5318322bb40d486cb137a31f4358434f888a3ac46b38eb11fa211141a785e316dd0d3e3c7884f186a02941378eb11c76111438c85bd069e315c76b89bd142a1b1c43b84e107f21e3c4278c35014a38441378eb11c7629cc22287191dae285443d827f0b7a315c4de9379132a25bc6268053015e151430384bd1b161ec454c8a5b1692460c44c434f8f1e213c61a8e1104de3ac471d8a73088a1c642de871d0e5a0bb4029810701660c4c55f83831cb60d3a396d4871432270455f834e8e3b178c75847198bc62db2222cabf014a38ec539878f109e3ac42de8fd104de384461a859114ae53c42c882f90e321c745a880f7088a2d1468d805314463dca38ec71d15fa42c45b0471d9b2e0ccc90a8d231dae2bb45108d9f0a861c7470f47198b222d1c5c28af316ae18448e68d208daf331c55b44458a962d3c575844511e51b065b28b6d0c562d8a137cabf0f1e213c61a8e1104de38ec7b48ead21ba52ba137c26f1d611aee6268ab68b5b1c542d6426f8bde09ba2d6c43b22d909be70885ad0c4a00b445f826f049d16b63c7884f186a16b460c868398123e322d6c78f109e30d42d68683157e3022358cd8b16b11a0e55f8aea8b5b16b402980a50d623844127878f109e30d407d8fad05f203f434186bb169e2d445a18b4501ee111668d8a2308891aee07e933103521b2c4dd8c4d0d7634845b746bb81fa4cc470d46b185da232c8f183af111233749aa816111f51a0e70880fd266216b402980fb1f5a1e3c4278c3516ca2d1c5c28b7107aa23cc68d8a23230116b671d878f109e30d40528e110b5a2afca5786b10d062bf45748aeb15de539c57d46b18f1e213c61a8e110d2f2afc7b44683893a4a94a7594af0d02473466745ada20e03eca6285ad0c232d942a18b568b5b4f5c99b84f10b5a2d045a98b590d02339a2d6c54306622d0a2d5c6811a3d14be34590d689e3419c01680fa89930f2c1bc849c875b2d4c5b0834316aa461c61c889481f70eb407d8b52893b44fc60d8a6089373dfc5cc40af96e61f245bc40a5814a1e3c7f740a5814a213c3c780ae875b03ec78140af88be120474780ae869f2bbc5b28e1716850a265a7863116810296427878f014a21a20e0c2a91ac502be38780ae814b) (ReplayFast.packedGroup 6 0x20d4122857d10e1091627b921f0a7e19aa089cddd109e21344218d671196221c4448d7300b6533c33086570cca13cc41582ad0786103c68188710b7a006c089861900ee201a089c84d081e207424e87e91196221c33288510cae03ec3308fad109e210c42086251a9e22745118a211a3626440898a5f16b62da45c38b3916ea435c2d080e70c0e10e47db4113903a232c44386570cc23eb4207849d0fd22274511866501f6353c08989cb21a22d9a089cd1b1dae207420788870cca195c07d86611f5a22240b686250b42167c06f84711fc2044c0598dcd1865044e156831503fa0914403806f0226236a1e1c8cb10561fa442880fb109a3eb46a783c31e120b544388d87004a3b9a6c3c84f2986361c591832b1619361e12188510dfa24cc4c9894714422274a548fb90b7a435c238802523d50f0e0b68d0318360f0a6b9cddd1196221c444816d00ba0a3c41a853f1ae535ee8908b729ae7232c6b9900b0cd535ce42788cb1af600726b3c83f1bb9353e465879b1a9e20fc4344d4f8fb21e6c46588638e7e218c4434d4d965e2d4c9b48a6e9567178c3ca84871bce149c5594d47837223742134d3d8f3a3cca69bc4fb052a33b43f34d338e9a497466e4d1f905e105c4154d198f922c32604c4fb00963022680c5f71edd33be0dc88d307723194213925d05a63374774888e8df306e42fb86f892cb0d9c4b2860c911f0ee446a888e99cf2c747df8681005a2caa669c0e500213336067909c998f118c3a24cbf88c60172656c199059d328e17782f100dd325664a83bf078232346514c9591763252651cee923411cb6396888c993700b445d866a992b222444587e51dd10326064806e99171a9c6454c918a4e0b3a645c6a9010925964a4896485eb0bd40374c678bd643523afc7390b191d0600c801529661d7c3a04c5b94162caa627c56303d9312e887887698772c7c58c8b2b163a2c6c345863124293076176837e919f3f5c69045638ac6158403742f799ee4cc215dc58909ee162a013c0d102da162200dc01b16c217bc3d682f7165621c44678d18803715a417b8027243e006c55f82ba804f15a463b87ad05ee2cac0138c1d170a2dec7d6862718762d444678f3f14150bde3d6881d18ee2cfc5b788cb19163cfc438886917262bf42de85ef0bea20fc278921f05ee3eb45c686fd14dd30ee2b483ff1876487c3d6802726562dec5c286270ad2312a013c8cd004d30ee55f94fc983b31dc9a44c1b80a619a44658c1a83230dfc1bc819107f5306e0298669103a189460e8c5d01f630ec60d8f3f189d306e61d8c1b183a317479f862500a619a440e8c5100a619a440e88a098a32d0c58c8e1915d5313e5908b651c0e2bca625cb7b0a8a4f6a624c3f107de021261dcc1d1836014c619cb4116ae189479f8c5d15da4cc45a980fb1c3530768b58c1c98530b6c4f24c1d80a631747d64c1b80a619a44678f0909f60ea4335816718c9303633d8e6098130dec95f816100b9032e065806e97fb3dcc14e4bfb960a2d645ad86fd0efa1caa5face2d19b229225f8d46903792fae3fb83dd11292f6e315910f1e611c1e3839024977f0fb41f58084975b15742ad806f108a2ea623592b4973f11742554acb972a2e5c5a6942d16752aee38a848b07ea1a84559d3250b5e0fd2555d24b25b929b63a0873f041a11b402e422d81aa197c2c440f58aba156c0378205213d027e2de8a6d237e027c2b1856100de30a42b1856100de211442b87911cda1dcc116803e813f46fc42b8a6d0b7a16dc1fa8197013e03d22c3c58723ed027e2de8a6d237e215c1fa85b7032e005c04f8aa30f2227f454b8e6d0cda00fc120930895471c3c3c58a9695370a541084a978a464aba538c849238d29b624391be8e631cc452d487f949218c443f4a6587ce0de2530c3e70109295e42b8d00946b159c2b2806e80e706646c7407180e6102c27c84fb146a01c4526c22d03fa1e4c16a8248946b03342ae858c80e301cc20584f909de01bc38a855b18f501be037807088173e7495e840a80e7211c42182ef05e21e649d7845d0f32210c17882ef108e4ebc424807319061e6416a884305e20bbc42393af10924af42408c7b0eda36744058a3480e713bc63d407180e601c40424a35884e062c1184a33972e2be45bb8b3b16d61a2c2a58c4e94274a841f38422941713c45b7806d17aa3f4a502cb5d0c622dda4fec7fd0ff602124fdd0a925a22eba4fac4851f1127b64648e4093bb1ad435b848713b704ec04249cb85c62cc24e1c0d500b926d646286a31165245617282e711d212fc48a40358bee00f401a49b18a8a3f624d5d1811872461a4cdd27f28c511be23f846e932f2d440168b4492d700f43d2820b24d23fbc65f8d5f10860bc422f93ae92d318ac41b8c7d13224aac43b48fb8d6e1ad404242a591260a9444b486389ee218a1ddc3bb115e149c45848e389f2161246dc077028a52e2468c5c71c352076465881c91832bdc5c98b6916b623445bf4829981a288240ec3af111620a440e802d0ca6006a414c3af1112222c27d82ed002a46a402e8f5d014249b240ec3af1112222c27d82ed235a0a2c8d4805c90330dfc371cd5b0a3b075479d44e3807a2aea258c2ed075e22244458c8d0fca05849aa820509410bfe2718570810b0214a20800f06723cba047c78d0e1e1dca042c08f010a))) (q (q (ReplayFast.packedGroup 6 0xd7659c921f1666382459f8d99166e2cbc57481a50a8a1bf45218ab91502044c8cf8b3d165a18c41ae88771d4e466c3e98901178e25d451191291ee611043488c5e834b2cd4313867b0b9a2ce42a286fd14862ae454081a51ea644a4152890d022625d459e8a15179106962e6867b0c4e15145118a21144e25d44c8902b1382249488c81a5034204b26d0cb35165a48247b94d999b3236763d38c189b332cc459c8b2f243e2ccc7048b3f0bf61a2c0128b2d1a4236640898b3c9b332cfc59b8a43157248743d390d51669364e42689108a6717dc2998e949b1f1eac70a4d87989a3d4a4b9c45912e614b21aecb2f0c62151450a8a0f14323b5c68d896f138229242b8844f08aa35cc30486070122052c6c38b351a9e1b1c096850106b9361e93290711d3e2cc26b9c7a71ae62cd493285f516623b8c3458b3e9ae719ec33b8b3f1c922cc25e4c6311b1515ee2bd820501991dd635280f10ee9291619d8ae8888f29142238bc899730f6465c41778d0e05dc36541a18d0e06826b4cc5700062922602c7150e2e42ba5e1ce6b221a4ba25d9c5d72485135604184d49577007c5e14247804a091a083c569020d266e43994988b5716fc2d546198b8e1862252c01f094922d691288b485ef15a417b45ad803216b234bc7050d2d19fe2df867e8c2715843094139827230120d2c5cd0349159651a93b883cb0bbc0f2455d8ac22aea2adc5591335036e2b28bb2819b156c06d406f819a01ba099c13300dd04e609c806e818f031c03740c5818a01ba09fc13f00dd02b6056806e81b7157403740a1814201ba046c08d00dd005e00b80da8287005c0a14015802a050a6b3cb090c622c12144c2891689353e313950a8cbf034432f846b0b1d34a634680e92229329658e8b6315de02ec5fa46db8db62e62642ccd9081d316e42688fb1ffa003a44cc5c71131079610281e498b32c4c619c33715f5306e1e584208ed71dac5c240c99fde03241894c0d87060dda17ac5430b823292179c2f305e908e62ee8238980713ec210841f02ce0a4402e4bfd8c5630325e1c6090c0e052c2168bc283e30f540f8403b8d02265462b8ed7189a32944de81531dde0a9401d4bfb87d2108226ac9951dae25bc50a86070c1237dc26a812d073241ea5f7c79506aa219c077c0ef25b52f3e1db841c964706646944aff8ab249fc2c28589216a119c3b84ae581a63892559c5ef1d99267e3a4921f0bde1d2490f899f0f5221b455987eb0e92487c408802d29f92ace4288749243e267c45a8749243e267c1e14aaf96fe23de3f58b8491171ea444588210fd623dc6338b7e91ef222c3f587a91042267c5a588f711962da24cfc5ef248123de44587eb10420ffc2c886c50f52091ca6d48118ab22e8c2f980d323fe210c18988110629228665388a115a5232e2ec8f22914319d42388e90911720842f78a588d73211c76286b8910b27f433645678ab2159c31193a925e921c62f98a589043487c55f882090cf2acc6654821a43e213c7a28821078520a64858c028acf159c00b807728212086137921e85e3211c17782f08f130cfc58b46d38f12404235cc7150e2e01ba330c48b1c4118663678e5711e515f61bf8d5b04d514a694c8eeb0fca4792267c6b50ffe3642207cb41168e365457543c3914247f2178c2f125e245b2161cb4f16820b0c5a343bd90a632121b7c4bd252d044e3d38112851f2c242a28b048503189c442424380ee01d440341139196044c43441659616333c583411386de044c66e88cb051e222c0b2899f077a4ac48f18d4f10820a04121884f1fd2213424e8851243e03ec4988a2307860a721b7c11319ba232c147888b02ca267c1de92b123c6353c1218ddd109a213c428849d1fd20dbc90f80fb1262288c00d83c397de103a1b7c841050102c6058806e854f42e49d9428f91963b740898cdd02d61f847758bcf1a9e35ac0258e45054e364c4658fad01f6353c421884f1fd20a3a153cd4f02261f846b58bcf1c8a3bac30c8821101e33740b5816100961f7c3e388cb1c7635a47d680fb0c4a15f41b78867054e0f0a1b7cfb91fd203ec267836f1655133e7f480fb132627441b78b2315fe2c943be8ec886df0dbc5be8b5913ca416a1b7c92f17ae133c1b78bfa899f24cc47b892f17ae450426786d32811133e2fd8ae4854f3fa435c8fad01f6189442191ed054e356c1bf83e704d621c404280190b7a133c29485fb08e22664557457d85b2090c1bd837f0796094c43488710afa17ec3308828955f2c745a98b6515de4f944f24a5f915e066445646198c32377246dc3ed084507860b091c506f60784135482996562c545c68b9318b201b2224c44916c118660898cdd0096210c8d488cb02261f847758bcf10a203ec6a78d6b109a3eb4427884319ba05ac0b38161009618943e388290c320f0c1bd842726c120a607d8fad1a9e3fa4465828e8cc31fac414889c8c33214407d884d1f5a213c42183c306f60dfc6ad83cb04a602141f3934d109e3fa4426840f1446288449889e105b6517c3e0457d909e0b6c592440f909a21447d6884f113a1fac5a58b7f156e2dd21e1cfe9048624c44998a23128e0f0c0128bfc87874cc445b940b048a316a147cc1b1e7e006c9988313048624c44998a23128e22dca05824587b62aba089c8cb110e22240b68ddd109e044c27b805d051e) (ReplayFast.packedGroup 6 0x396c90f878f061d0b0e72d832918fa21cc17c83531dbe0b0a72dc32918fa21cc72d82891ce5396e63e919f10e6093c739464798fa36244af83d319f6053c5db84e705ba0d6c4c986c50c02191a4b8c33f01811c7e38f832915791c7e1978ad9004a135e1968aac88f71e4c8fd445981660c1c0f38cf50e8d072638f81c888730b3446e81b91a8e10940258fce885f10bc30390d709ae10e4284845912e211ea72bc02d1dcd36de22e8db70b15395609f837e832749fc32a81929ca70a744278f448acb28d4866856497b304f45ec4e4b8f2602aa70ec0cd0bae49f4872858b154e00fc037805d08fe3872724d0b7059e186a722c78b0155353e33e8d4e8a1f11e4284850f0c0d3906324813d0d3e35f271bc0c70b1535ee149816900b9274e6bd8af518862d9a110c2210fee0f5c4e949c98fa627249fa4e2b8dd638b2711c53908d212d2700cf5516a51c6677085bf089e1b1ca7790d6820f029408987a1170a30d401292bb106220fc4218afd16de4d245b0921f1a7a03945bd92bd22f60c4c4d080b3020d13569278ca2853b380414e41c396c22dbc53589a1137a070c826902323921b2c06f80e709aa067438c81169a1b487c2ad80d31a1a456270ec4f3095938060128b15066e2bf23afc0d30ebd138e5b793452046113c29584e29bdf3eb47e945a980f201d416785a89bab1d0c0e99004992f21142b1876d0ede123499a4c818e0a3f625eec5451f892a8e08f80b0932f265468a9186910332e461c8dd487a31c5438b806e81c7038c1e847e3968a18ac5a747338e66162a28fc7e31ab61874310851f01091f8e09e8bdc8ebf0c041068c970b160c4c2328ca286030c5418083188e7b19dc3408996877f320442f4301908e0c0465142039dd60efc10141a58e260692101c6671dd632341068203062e211c651872d88ca1d12101ceeb041a199c6468583040515ee29482ed0af63bac3298881041a1cb418b82038e8a080c0d2457b85da15ec5fc8c8d0fc6035439e93c10ebe212a1fac85706aa17940788aa307e90fbe42a8d91115e0fbc47d4d6999163ff40424d318cea3802145c28b06f933de31b890099d3152c69c4c5f85724f8262dc1b101092f4e195943a91ff28545118f5311fd1eee315854b17b61eec7ec4415997a31f43948877089e105252dc8731a3a37fc9a58c5b17a61f2452d4c5b801e0ccc8da4c598c6235a25e6c3d917992e7e9e48cb6903711fc241803d0b7a11bc08c811b018a06bc0fe8d3110352b4623f8b9e893722fc9e784cf18b5003e00788731bde4d2c057c5ef0019003e70e88731bde4d2c0078c5f1a3a487c05785450c62388c46c8fe9004a33dc5e982f719d2387c8b1400f90e637bc9a58c5910e637bc9a58ad10936429c62f8d1d243e02bc3188e2311b2003c6748e19004a2f4a568d0a715a221cc6f7934b1a3a487c0578c5f1c463fa43f585451fcd388e4398def269631644398def269638ac24d88d90d02388a715c8731bde4d2c7158c59a33e3162715c873005a02bc6f7934b11b219dc711ccf719d104d623f845d026936ee46e82d51b7538764398dbd1845386e92591e09b7714fc6dd4dbd8a7e36f2568cd1d15a136f616a88dd1b79371629b8dc4801f2134a0e84cf23ba003a68ece1b236a21cc6ff934b109e347270dce1b0652429a70dc8731bfe09bc9a54e11827e02c235dc6bb141d381e4628e27191622b2700d28f20d937fe6f7833523691aa63548d989bdf21cc19790a718460cec01c8bd29bcf04f45dd4de1855602126eec9fd00d619b26e5c54b0c563d0c2cf4dc99aca1bba6e2c8c7223536ce35786ab010936c64168a03100d2b463e48b8694b703f45688a5b153221cc2fd8db1248248943d4919d169231646d988bf18be487c6eb849b015e2adc5108c191ad216fc6744db39a1e21442f98db1248222d26d8c8731845368610f800a9ae723744fe91851ae536661f692e29ae727f404282cd1059084e172821281df215c5d393250b6203c40778a96974f215c4228ba70ac500de245848d10ae00da68cc9fd105d31663e48b7c984731646118d189ac31a5475a4ce98f922d9a62fc7c916b131665898c2398b2308c19c80252695041e62b810698b34f4c68c87c92869308e62c8d19066e2f4e3e48af497930b4c02e4b3d8f2214d44154b33918e1fe41f48ef691b706c446d4a43a6423e4464548998016508459d47898d8e1b2c2708bd28eab33a43fa875489bf1e34055436b83722374650400b80160dac1378b1686d735841b58ed900150dae2fd8ae900161e3c427836b186a2cb21b5c00b04de1e221aec54b1131073e0e9820e8017002c3d0835d243e2ccc5978a4315722a040898d73167a18c426f80fd1a22009459f8f73144230646b481cf06d5137e1ae8b2f15d22f2459a85cd243e2ccc0898b3d0c62002c6b987a109be178c95d8ee31b422cfa26fc35d165e2ba45e48b350b9a487c5998113167a002c6b987a116722ae45408b31116e42c44d08d1b165a315c63e8c3509be213459f4bc9839e002a465c79b18450d76418800a834b1c44037400b86ba2cd40d285eb00150d761ae81a517922c0462f80251195317e19b8ae897931e9c2f786c52482091ca5845d98bb23c9a1aec35d0349232e1988b2c86bb1e9c46541a59b322ba490f8e09167e2cbc5998b37034a0d742e192651661)) (q (ReplayFast.packedGroup 6 0x2b044088add053a2ac404185bf204626fc76b8d1b0f5a17ec01e8d9f0212435a49ccaad07da2b6414e8d931561041e1f68ad90be60a74558881112a61ea492088d71f9a2af44208843020e24e24a9c3ed15b217cc14e919d15611866566840d0c31236e313835c90230fb40898ad88f2f0a7455883ed18ee2b6226bc3ed15b2135c1378ab489af0a7455883ed15b21e5c43884d68f2f0ca455e8953158a236c56e8811053a2ac41f68ad90f2e2b044d98ac900a62ae41618a21065a32c455694f7159926ce4a98ac50a860ca455e82db11b62b74408829d15620fb456c8797109e01fc04186310d1628e455694f7159a16fc8118cc9137e1fa468d89311ea21bec79a495387da2b642f183ed15b20a7452c8ab092730ca455a48db90220a7455883ed15b21e5c4279197225629645668abd0b7a236c55a881d15720f4c49c8c77158924e603f8083081a273c66748db87da2b6414e8ab10f2e213c8958abd067e2444556481195c20fb47e88ad88fa7214c2b7476b8ac60fd624383f48e3f14dc69386ee8da7196c88e46478f5614fc70a8c8b002636ec16a87ff010a06c446d804b0de915be4628e071c4e1ffc6b44505975a2e82271c7a50416123e188884708b334fc65144498fd2004a044c3a9108602246048888888b1e949334435944230c2206c6770d0208521a3c365068d10067608a0087db0cbc19d8335156a2ab455e829d00722ac21b6c79f19bd0d9673c81fd01990d1e0698e79040e4b5214ec34706622af414e807f01061e9c18780252576003482a8acd155a2b142f78ae10d02487c07d8618853b0d1c55f829c868f0ce456c429d866e2ab2144cf9f10bd0726315835c8387328c20541758a0a1b2a0abd27f1c91053e0a786370c6a24120a7c87b10ee0e6c3e9890480db01749258cb48037344c00d829d248253f4036801b053a1ea41b6844916f6044c3b58b6124822d445cc8b8514d62aa457080fd02ae2cac60c93491f5a053c62c8c930385055e036801b053a1ea4089876b24822d445cc8d891832053e50c89c1142a3b5c00d829d00da0db45bd8b6102262e642718b8480db0a743d4806d10e23064123410781a645648ff8811004f162c013844480db0a7400d924129f9006e2f785fb29fa0a7400d876b0bf6178c2de806d171a041c5958a0b1cae3eb2083c29d00361dac57e84f116de2d845c28e531726487c37e8b7b1f5a0b2453789a1167e315c4c983a317c101b614e801b173201b40838b2a80db16f443985ef0bc617ec5b0876b09e22dbc57e943d00da2cfc4ca80531a2a37ba00fc289003e0b0c5cb82f926dd007e63e81570476053c741801e82af0fb40e482f91f65053e1f68c7d07220b0c0e4887b1cd61f1c4af895305ba0d4c11d801f0c82053c31b8361068e0d045a28aeb16822d1c72585ed22fa0d949ff401f98fa0724735839110f6139c00f827d00421c7c4af82dd11da249c20083df07a62a140ab840d000205d2200c01f12be4ba40e3840c87db31f416181c91cd60e4443d84e7003e09f4010871f12be0b745508b4d07a64ba467d81c7029e23b46d589b30f6e264c81a840d0476191a0e4c2c3065e2a840e4801f12be31f41c88e6b10f610d41ed92e9038e103411d87b7003e008463e8e6b072221ec273827d0e3e36ac14482dd05f20fb44c9821f206a100221ac2c312be0e4443982dd05f20d4c0a38641029e2e041b088dd03720f2ca07440d803e31f4735827d072221ec273871f0042425a1b2c45922010726161832f2659055e00f8c7d1cd609f41c8887b09ce008438f81c919ed02560dc8d470a6e280c4198d270096466200fc95305ba0e44183801f0e3e257c63e8e6b10f6139c0ab8095091e23b44938919086a0d1c4c987b706be0d940be8091081a04ba21acc7d1cd60b7404a82890586257c5cb899307b610d2247cc7d0fa239aa04ac6d312a60b741c8830718fa21ec73582c30e3e1f4404a856f0a82055c31284e70166007c476891901820d1c81f8b5c881b37dc06044018d8a3e620e4cc7d072221ec31b8e6b09ce1c7c4af82dd080207244c943ed8e3e31f41c88e6b10f618dc24782e085132c8c63e8e6b0f8e0a2452d840d118a0be47d882d50f3e37144168801010a0fb48c7448f89ce1c7c4af839105ba123c2008992881b31f4144839110f61894591802d05862814462832d15f206e4884840d19150a2649c828918fa0e44735895f05ba264c3db92a892730a2463e839110f639ac273802d0e3e0b745238a85168a264c247c70d0fa224e2144cc7d072221ec3128b23118a00b44af887305ba39d41448b450a9618045a183610d46175463583cb091e1bcc4da85370312401a73acc7d072221ec01682c31cea0d045024e7598fa0e4443d86251646231473a86a30baa31ac3798189246e3a2273ac02d05860d045bb854b16d539ce37e8b6697632a845318bb09cc322bc45683eb1915396e3548d7297a71e7c8fd4b23805a0b0c63e839110f60cbc7d5493992be409c3db89388803180438081c7080124e67e08364839309f449c81c88a47148c5914733908a1cca541d241004a0be45e9909485870b0c369cc7d14b639aa161c83118fa396c90f82c31cc239cc73a8a8311b21b4c5be4e7598fa1c6c7308391185d39ce73082c31cb631f41c88e730e3630ba739d21f16b223643694e618586) (ReplayFast.packedGroup 6 0xedc1c1885b06aa28545078c4d19da32cc42f877908d20b8c39f86fb12620a3c29d802d1a3e2c543f48bb886ab11a4582887910f61f1c312863b1ace17f45858e45037214e42fb940d0de212ac34c94ba851300e41dc8b1307060a221a5c6250c7634045854289961a374437f8289142a4a344988541220e1d741aa8c0503e90a7601c93130be2034c9999159160e352c18a8b0107060a4c95e8b1305c6156c2338b090b16163c2a580cd0c4a081443d8feb161907fe82386f6837f3c6c04241798e821dca087c70f09aa34f483793148193121c3cc8ba7176900ce3cc84870bca03ba017c033005e2a743ca884f10d2032446c8a84819300bc54e8333157e29d2018c7e9143900be0178a8d006600c462e8a79006200bc54680331c9e0cdc53a4033954210341978335067229f4542803914f100c614e81bf02f229f40878aa1005e2a34018803311ba2a540648a9919aa2f945038e4d0e6e2a249898a74819305e453e879d03fe08341fb834b08be11a465180c900b90d2e0bc8a7d03fe081410681bf0682237454a88c715520a740878aa1005e2a340198e1d15121c143f5834a87ef05e453e81ff040a08340df834111ba2a5414e810f154200bc5468033257a105c3ed853b1a7a11a441786fb1c3a1fa4544834b8b960e1a0ffc1bf02f229f40ff8179091e29f21a0c4e305eb1e7c10581fe853b06fc0bc8a7d021e2a843bc877f0ef629e454c820b09c607fe95e87db1ec906fe542810f066a2a820bcc10f065e2a82087c8bf1552043c54c88d7152a1fac0898aa50dfa00bc546803100661d6c4e88be5144a224c33a867b037e2a42087c02f1e7a2a32017c1ff155200bc45f802f03fe2aa4426829d10d100be0ff8aa9021e0bd4548854b005e00cc550877f0ef629e454c8341154a0d2c0bc87dd07ee43cc2d3930d0b8219d454a8e1b15110fde0878aa10ef62a6417a8a9103fe2aa43bf8a7906822a941a581790fb6152c4d08fc505b20fdc16d8a7c87ef082c8f7434b806623144638a95150a4c342e286770c56372c4d08a7d18fa21ec1c184e282f30d04552810f0ef62a643bf8a7903fe2aa417a8a91053a05e45448ce3210a11ac5d686fb0416082453e834b0a9600cc879930d0b7a2a545538aaa86970bd4548854b1d3226820bcc5910b8205e431889a118ae31f46ed844f0e8e082c53e8d892282007c5428a75150247ec16a83e9049a1ffca8d8de28683043c3bd8a990efe29e40ff8aa9053a1644018803311721f6444392450df620fc17d8a890b8205e44d28be50eb61fa44569003115e20b452f85191bc1002610580090e8d0bee84282091dd507fe17a8a910a9600c401780330d160d2c2d3410f85ea2a442a58031005e00cc0878aa103fe169c4d28be51b4507fe3458677003648a454a410f85ea2a442a5829d0b221d24017803307ee2a241a085bd0b8a172454a8a7509ae27444eb8cbd128e169c33a868b155207fc54c86fd0afe4a04227810f154a31f443c899307060bec16c915914f9043e45d865d0de616142c7810f22a115fe3e38dff254e2a920ffc5bd053a1c6c23581ff07da490a26bc5bd053a00c40198cd50eb22a6437d846b03fe490a1a0c2f51522152c01780331782168a17ac2f515420d0454a85c5005a2aa4019802f0d021694018834a86830bd455083410bee103619d8a7486830bd4550802d15521644018803306822a242e0834b02f10d060168aa90fd619242ac82f5154200b455480331fe214fc54c877b19ae2f945038a2510be224c2e4867514ea4c84a0d8a85068229f217ac29d0e920bd4633921e85eb00b4554803100660bd41a5c9a517ca32da17ac02d15522a54340802f0066169c2d2883b0b8e29d40128aa9006200bc5428d2107aa38e214ec29d0f4e2a8214ec7790e9200c4017803310b602ac548854b05ea10342de85c50b922a5453a829d153233544eb89470b4e19d429f87ab26423eca14ec2f5053a29f217ac40d0e92216c0558a910a961de42c88031005e00cc2de85c10b8a17245448a9514ea0bd454c8cd513ae251c2d38675068a29e429f932106962a121a2c0d30afe0d1c01e81af19461ab408c42f58b822a242e48a750b8a2a542de87a508d60bd41a2440d8e92216c0558a910a961de4018802f00661c148aa429d8f4a0a721f6c7130e2238da1a2c0d30b161ccc2c788490e8a49ac92542f5853a29f410280d3019a162a14ec34514f107fe42088450b7a2a643a181ff019a2a242df85c1152a232c55041ff908216f454c820503fe29f453c83451a4a2a8210ac2e521e904263c88d6305560ef2083c0411a2a44540738c4d05ea225c152832521fd020e6738b2080ff01d40c840638f5647ea030d07501ce265a02fc11316ed011612780fb2662011479c828305b601544e9404580162ee451082c3274d010e3218fc880830a7455883ed15b2135c0848ac9243e01043d685c28083135c0848215020e1e5c562805f00c2010c0318041008a2b7c03f8083159a10342e383c48213041c3cb8ac500fe020c2a5861907da2b642fa81088b870fb46338ad882130fb456c85c30212319c56045c387da2b6414e87a9156104260838797158a170c1f68ad924522b8407289ab07aa53ec55e410787da2b6414e8ab1155a041c9128acc820f1e5c56283ed15b2135c5568107243e2b2449c8ae10d16)))) (q (q (ReplayFast.packedGroup 6 0x7a2252c02f00821292001c041005e000a033c02f0082019a1b4c02f00820da2221c041088523be02090e285c3010417048ed805e373a475c02f1fb923a60178974874301041d048e7805e45ba160c02f00820b02472c02f12d922ee01780412305226601780411f81223e0178041147921be020802f24e92046020921c8f370104945479780824a223aec041005e39ba3a5c02f00823fda380c02f0e011d0e017804119891cf6017906a8e6f00bc81a438d80820e32399c02f008242a238ec0411f311be6017892c88a300bc02084508def00bc4374007805e001a378c02f11d51bb601788e48d5b0104017890e8cbb00bc0208fc68c3300bc47445c9805e2f122e1c02f00822eba2d5c02f008224322d2c041005e24222c1c02f008223ba2bfc04111d9156e020890480930104024451f8082240223ec041178d11060208daa861f00bc48d424780822b8a11bc02f008236020dec04117cd05960208be28143344c427921f0bde0034421884f02ca214490f82d70afe296c2f78aff109a006c0508625037a209c9d5838310fa283c6268ad50882267c9a741bd94b61bb456a934f2676168ca728d2328890286427921f0bde2bfc02d88410b0a162485a845d19ea02848f9826704020c3a0b2c851109e487c16b857f0f4e17bc57f884d003621040b28247004a087c44c81bd046e18942ad8584846f296c43b8dfb141e313456a934f0d0253920dec7a7109e487c2f7884d108620fc03c853526c208dc889913d037a12ac22e813f04ce44cc4e641bd8a6a11f4292813f105e0a544e641658f4e213c90f85ef15fe015c02d884d1086059416988d9248200fc10f800b25422f640de82c5010a14d438e883282cb2144427921f05ae15fc52d87a71fd217bc426801b1082147c50a8a0f1d8e313456a8675269e4cec2c1858b089e1ca43be85a307aa22544cf81648b472d1c39e8b428b072bfc02b88411b6e42cc6be862311ce106c2c185150955147e421884110ee21e431283832802147c2c4457f8f4e044c428884f243e17bc421857f16520cac5898247248253c22bfcd0d001a53c22adc9c71c91147e859851e8a731e6c6768a6c861f2134421883f03224e5479442f7804a23643d3830f05ee213400d8843107e34f48378d35257a017444b831302c6306a28cc5f723d513d69258e8889af0b8c59d448f8f5612aa20bcb9716762e3c5c486fd1f6d103638a871701e50d560dc85e506aa47420dfc8c7099e06fa108c5e50eba121c51593250e2e520a0ecc1d9018a1c441084325918e00b41d182ed18ea0fa41928efd035a050c00a80c506250c961d18bfa861720ec3408ccf064a1682034c02f054a054c034429d8be2123c8ac428986720a22147cca3109217c420b428980720a241768b01053a2c2c14785bd0be217945828b07220e0c2c589840d162a0f6c3408cb10b563edc5118cb31c9a1de43a584d5161d0c2e651842905da2c0416c8a3b0c760c2c3bc84f509aa1f1c6408b0e8617010431d8e4d12a2280463e805521e221dc43d84e504fe4162147c02f008200e4144829d161628ec07e848f160a172c1858b15005a2c24147840d1626135c27a8e4d18b2280227acca3108e1de426a8f1f2519135e31382d90f8e3cc47ec8a15196639343bc84d50e0a2c3a206c3b9117a34cc444430b8072123c5828ca3108e0c2c5118a21196631f4726877909aa4a3422f873f0f8e34cc6f48b1286170bb45808cb11ed62c1c33a8f16853b328c1768849007206e42fb848f160a0a741c192bd076e0ee41858b13022e3dd426b8b15081a2c2432589ee881b0bb45808df7141e31342068f6a89af210c6b693430d590a7629f82ed053a17dc0dc88dd23a24c8421c842106aa322c9b981990d85123e6518849082f034c73b440d8cea1a2c78b8b06853b135c651428980720a7458282890b7a172c58581b923a20a242de8039053a2c142e58b0b0b820d5458343f7841a0c421aac53f264210e41a5c6a10d4a0212144c039053a0a241aa840d06962c4c6a5831124ba02cc100805d091e217c5008c571aba00e420b83f709ea13ec58588d50df1123e0178311040200e492e805d1a9602cc586829d160a28ec3bc928d0ab62c1c88387df19de35746e9841716163eb458a89951b0e041a1a5c40d00720d54144829d0a32123c4d08a011442217c3bc834b0afe2c221a5c039160a0d2c29c457f8072156c58387170622074c6a18b15230e0c848c0455b8e2e215c2438d2f0ee514e601c8b0d0a321c5c0168b151bfe21dc50785390abe1d7229cc02f160a28ec58391071ac2041c33a868127d62c2a247c03918fa123c1a58b048a3300e45868b05161e37b4500834b18fa123a206c289081a0c4a26bc5f71a8e14fc99082cd27f1123e6ff8876881b0314059803906aa2c34144829d160a216c18881e704222a6c146840d161e1c54240848f005a2c5437f8ad71a8e28ac6ae8b0b160e2c4c6118fdb06362902247c02f161a2c1451d8b09051e105c4ca8c571a2a280442f877922da215c4298d47160e3eb47cb8d29020d105e1478b09160a0fdc524857316162c4c312888e881b2c346f686fd0ef6280447a8c571a8e2c2c1fb8d5d18450fde5828b09051e40621aac28906220c4c102820d018a4c543888d3c851300e414e83a316020b8c14492bd00720ee458983a31602) (q (ReplayFast.packedGroup 6 0x4f403a86e105da08d403d929a846b404c26f823480f7006403a855924fe09ac85b858d00f6131c1d9816925420f220f2c13d00ea15640508c1303ca49fc94d90b7033242d42c6824b098e0174135816900f5092e609813883cb04f42ac81e508ca0bcc6d2913c83cb15640508c13027a079489e884705da404c3d18235846a1d1414b828a83cb15640cc87a103c902ae09e81992536156412581e50156066409e929b29ae092e2ac8da483cb01dc809871106e5053e38887131ca9045e187889681cf135c4f840af8fa21f3c220408997022dac9a08677005a2dda030d0bd06dd0136307860b0e0218b428f4027810a01ac15881e48023321c220400f917a0fa4044400390a2213400d80a11a26044c0078011000601845c18b4f1a46288c5138ed71a3627042fd8027049e4e945af804d0496373406f819d0166045a013c11300c2213c6898b8300220284426801b001e2d3c6918a23004e0b5c0a74061801e344c0308b47015e009c28940af909a21440508d131f5a044c007801b00c22d1c6908a21132231f40088b710a96000c4218841107e093c33492150652520443d86090c0e17ec3e38b210706047c25b92c906f6356c1bf948d06220fec14381d5018a48cc02e845b092e1132030c00301fa0044689884d0226003c05088511f5a006c42780af148e2d145a587e30a96039c5a085bf007601845248b19088602cc68d948d070621ec2fd87a714320bde4e0871881cf003c057800310a2009c58c88b5202902be001800f10a202bc01388b51025009e00185f30226344c05088431082009a057c84d003600446918a2118fa288c76b8d13022602844288fad049e448c90a887b1b120e0c1cc839b015e2c7c5aa85bf28b25232057cd13109a044c00780a1144231f4127887b0706002c42880fb1322288c76b800301fa3eb442186090c0e047c26d837b1ab60fec0b880af025a249449389170afe02fc0118cc0815f344c0508113049e214407d8a231a362884008884d0036213c17380e713263b2c0578b5a80070044689884d0226003c05088511f5a006c42794f105ee03ec127933100d22bc45758aed15e628dc1ea8d231482000c510406981ca0f8c47989ab1a360f547928a4700d2110a17bcd13109a003c428811329e200440508fad0036213c2e383e305ee0ccc5a580691631171e689884d001e044ca7880110142006c5788aeb15e6348c3158a2118fa0b5c6c58af48b4f05c409642f7802221340508d13001e0f8c17c88511f5a006c16b82f70c5650ba1f1c33316890bde0148b4714ce2df2014c54b01ca0ccc2e3917b148e346c2214011801e21445a194ed10a2044c5b6884d0142003c5a18d130d823eb400d8d21144231f46c48b1d1086210407e8011210e009e8ac80d3004e5052008c85102262db442680a1001e2d0c68986c11f5a006c6908a2118fa362458e899116c6210c07d8c9310f618240058383023e0dfc188828703aa1282007c02510a2003c426801b1a2602847d68011163a23640148a211ed6225c00583cb07463dc4734402990a2003c0088b1d02262db44268d1301421b047d6884f001a16f42f780fb16a60bdc4a38e1e8023003c17c891a801f044c0148011001e3e0c68981131706213c5c8854b05b60b244d08c5722962d7c16b8fc3171502be2a5884d10a202846898fad003602bc4d08a210bce169a057c54b109a02844288d131f5a006c4218c7d132221ec3048383023e1af41bd8a230796256468d87528053003c057802880d30b6c80e4029801e00442a5884d014221446898fad0036213c4218b7f0c56428400580690b8e00a44794069909e009457b406180c2152c82e82db265e01a401d8c890e121bf418786191dde0a942d540698a96481c4c9893107c626844de8a21059201a2057c84d003602844288d130022152c16d8fad186d004600782db109a02844288d131f5a006c4278b75002203ec61b4011801e17bc541400f815e344c050800f16e22d542df8113049e214407d8b1f109a2de44278b751f5a009417b8af116e6310c37e8f0a801f25b442680a110a2344c7d6801b10b6009400685bd0bde25d40078893002228842cb80e5121a0d0a4bacd130142044c00685ef049e16f4012854b109a006c4218b8315f6039416489ab1342346c873899114460e8c35e400f9a260284089800d0bde093c42688511f5a006c0078383074621eca90800a801f25d400685ef0b7a21344278843062602cc0078bf51e2925d668980a1022600342f7824f0b7a00943d388d90a9621344288fad0036213c421883f1a7a41bc95e805d28d210841e589ab21760bdc1a1496d909a028408988511a263eb400d884f16522c84592862b0a96009457380e50592171c4d08d1b002226ac82e8991137e1fdc1f185830c0e27544c792108ea71d4c2d346f18de2249a4a9cf2d16b51f963328eeb133a1f9444449479ce62da2221c9af142a288c30486071ed6110a49cc5c9088124b62d28440923721449fe421586522c720a7cb9117162de459486fd19d100be0178214820f00bc08340418082053a48ac0411761243e0208fde921b00bc0208c588f1300bc020878891ff00bc02088fe86df0104017836e888f01040178446921300bc0208aba807700bc01d4905808200bc48a40ff808203fa480c041005e27ea0f4c041005e) (ReplayFast.packedGroup 6 0x7c637081f1170a22fc66182b50932352433342b5917e000c3fc89f71f1222bc38b82b518c208ca0f8c6e1168e18445b2826f03e22c82370c7a7000630d2308c5690c2217d45b2802d00a6006c137800b16420b0c4d08a2110ce009499886e090cf433c5a346e1804a46320f8c1f107c51b6e33d8e7d1ed50d3e4ef89f10f7e1f0417484bf0972096449c42f7828223340018c9c8283344c4708afb10ce1b6c5c182f70dc219d41a7814126a1219e17b88670a822fbc9eb46db8db61b845cc8b4f05ee09bc59488691195238636d82f704de52f236dc2f704de2fb217bcd1310ce2d7c370921f0f4e2e640018b83049e0d3c4708b6d1ffe30d417b86db199d23862f187a700063b4c60c94f085ef289c4e08a2310ce2d7c17b86cb0bf6311c57d40679342346c62b8a231bb615cc229806685ef288c17b8a26919752b446748b588aa18bc6ed48b1944226445118ed70c6615cc0a586089153223c22045078a0e222e2d2942890cf219c3a28b1290cf219c619486b8092263a433c7a70ebd1e863d0855f003a1c3c43348698006403c001875129e11b86914802d0e3a2bec43485e30bde2db412786e090d31e9c157c00310d90436157810c8dc31e9c9148b83005a0f8c1ae9055169d0fc603a83f10dc11586388856110aa4eb2432c711087a1cfa177c2ef1b85216646c80031e0a087a2fac00310d617d2340c9410b8517d62fa8681117e3eb2428c52b09f91a062d1868104de0ca404146818d021d1490f46818b460cc4340484f8b4a02ba33bcb7f0cee2da2340cb0b0cee2c1a2fac7a70be919de3408677003600b41f1484d916222b43ff8bbe8fc73aa442b84870d5e2a5a3efc2871dd50fb6235931f108a0fb23d1c8450b111d4e3d5853b0969171642d92270f46171442d8a8f173616f43ef8b0b007a00e43a984de8fbf08ec42d8a8f0512500a3d1c85b151e2e6c2de8ba5065e2a2c8ff828925261e3e01e8753999a2b9235ec4850a6a12ca333c7910ff2042497243e38f4e36e41f145f5800621a21f1c3e31a262dc21f1c05f16aa000c4328b4507c61af202fc5f510b6017a2fac5f516c61b147d68569049e0f8c5848667163e0cf470c8b45004a2bc2333c5f516c61b147d6801b16f2199c5b9800314a609bc5ba88111a4221ac5a245f58036199c5b983e316124aec5a2833d163e09bc87b8b7485ef3b5c68d82f687c7000c4888af107c617d400187ad225517d63a985f51a26093a3afc0031f9917d62fa8b550ea7000c42d89a318e11d160018eac8e3b000c68745f58bea2bc4360c003122117d62fa811316f117d63d685f520aa0f8a2fac32d163e17d41378b748beb0cb458f800318e2178c2fa8fad0ad203ec5b886c10cce2dcc37e8e1f137a3d1471e8b448e33464444a46c180063392333c6670d8223645a247098006403a36aca6915251b060018333201e2bc2249cea309263752333c3c1168a199c35ec3311611199e0018f048783000c3a842cf85da29720d7c07900ea0b3a0b5c16b07820c4a08ac1af242e0452332c991134117ce4ce933e8b5f41b47548c3f0f221fec2d745eb84ba09641b745e7833244e22e3c5f30a21159e4bf8440879f0f3c1b742fb8f4a199c64682fa87f3016c1fc456585de1c5c425451380de1622288c0d30ebe4b4c06640ff81fe0d82277c55717650e4e1c9890e89bf034c2f8803d28c649ec08c44db8e2a31ea24bc6650fbe119ca1f436590920d92236cb810cea19ec47e8b768897034c1058300846b11b411a441b800617ac46543fb95ee07245ba428d80ae07741468c0a8793211495680cc874b11ac87243738cca44ba0b7c79d21090346068816e832f065c6bb42d799463042158c13f0ac90a2e38887130189092e5d6903e846b1f6c3a3421583fa33fa0c6c1590e3902ae6f693bc8143288c4708ec70e5d021e2ac8075027a021c00c80a105da1b840cc929b0c460eac2258c1d10960a1ca1240a1810e006409e85590142194c85b8d7d0aca131c03d83b30fc22232050c18d010e0064055813d00ea156411a82150cea06643708847051602845108c7d049615942c2424b8c4a04e44dc40a1805a006c0508ad51126222c125428b8bde08d2125c2330f1e318a10ac075027a08d4125818d1c8202ac04380190ab235f4311841b0c4a112c4dc85ef005a04e45078c4d00360a2c2d182151a46144a145c02d0036028456a8a590f1e45b2125c5591b66106c7484235831a2fa20f1c843108e12047c4418d810e00640558e41027a01d42ac802d07ce379c3708847108606346be929b0c46106c32884b70daa094c1428a0d03c606b40c485670b7617bc56b901f049251ec3b687e9245e022411a41e387ce04f40c68d7d0ca21b5494d8285074a10720c6c3e71bce021c00c813d0ab2063412590b70aca131c0f1807a849706341f3813d24fe19440f1c3a5299a1b5209cca5b10ed021e179813d00ee15641b98199070204e40f180870142212a043c55905e601dc1b98199115242dc2658059027a0e0409c81e3216a3d8435786750b1a16144258087005a0e0c055813d1bce327c069885929e2347443c8a0f189a4ae45cb8f7b112d021e2f88086846b2e5c8608ebb112507967c58b94815704f403b855903ca02ac11a82f3049644f41c0883f24fe42dc265813909de0754288423588ca1c4400c81e50156))) (q (q (ReplayFast.packedGroup 6 0xf94530440182660dea1f1c853119227b49a18e6110060212186c0cd191e144a0f8c1fd061a03342c44193837217b436992bd0539023e1f18b77011e0ce4584408f811e0f8c5bb833506762d1401c8af082cf100442f4163807205762f8878f09bd023e0478b1e82af0b546a3415584160fe44b540f58f4a303a076c1550741036e5038be51bd5032e2298721005e27c2047c3e3065e2dda03dc4d508d63a3c3c5870f01ea490c2f885ef0b7a2ecc6718ced0c5e023c421885302ae01ec065837b0de1032e0b0815d049501ee0ab878b0e1e338c3ec808f10a603d497e92430bde210c26a8ced0c5e11ac74786110be22ecca6b87c7032651dc12586751e9a032c0b1826b01b601ec87c93a701da07c426440ed81da39ac9178b2682af1e2c3878ce30fb2023c429884319da2b6c26a861108d63a3c07a92430be217bc97e8bb329ae357c3e383cb02ae092c065848118f6059c6ee84cd033251da0b3d3732a2a1ab20abc6250caa3eb4286887701db283c62688971dcd023e3c5870f19c61354676862f01ea490c2f7846b1d1e2b6c30885f10b7a4bf45d994d71abe212c561808f0d76121424080ed01960bcc0ab824b02ce148c3fc86f08a4716f43878dad047e1b5c2918be91b321bc69178a328daf10745f4408f89aa1e2c2358d5f0e1e338c3b1808f101a2ef235dc9fd253d18be0b4804b049513563c5870f01ea490c2f885ef25fa11ac6af8ce315b633b426a820503aa074c0eb8d430c5e1ab6356858d0096450a356d0b31af60dfa317c21f21f113563c5870f19c633b407a846b200a135406a858d00960c4a24ac49504d503d65d6878b01ea29cc80f46118e262ea2289c0cd0a25178e16a841f18ca47ec0c589fc8b9b214c6d6459799da0fb2297c7a90ebd054e4df8a151446054c363887710f61bdc270879a8a1b51b45ca43ed8be20fb2282c9310d590f3e499893112921ab485e83cf0c0d138e95b8be889a721542678e27010a23ec7fe4405a5620ebc17684051ba512665ee8b5c8927349c04244598416116493443f985164c22107c00d16b6000c4c6414f8e26211c534820f029e0fe2221c79d08d617a429f83c1096a082401f43c18f3a11ac2f4853f249614143b0430b819e0a2c60542c3897218bc3034177941227044ff8c4d02ed09b64698c1e83e3107440f842081ef2d0405bc003156502964e88a21114101a600188d718dd017e30c8982808b1c5c38a80c503e900a67159180802f005ca41400d9a2638240f8801b0c7615a4022921f07c619ec00680290dc2017c7b5912316862d2c52388111691017e370802903e2011400d8569243e0f8c33d85450c76017c50a8a0f143231344b789c11126225c15284610c0e1824792850d02fa1bf42e189311246026c09680470292141c366405f805207c431d813880530f0400681f1008a006c2b4921f07c619ec384933115aa18ec2b48a231442289c76b8d1b138230b407b86cb03522432006cf3d005236740068b0d066e2bd2006c029008a36740068b0f066e2bda006c1f1005201146ce85e3003615a490f83e30cf6151431d80030dfa003417c8ed300be291c5758b03088617345d58ed7008615cc47480b90a3d017e52d8e0c801b1bf42f181f1008a006c2b4921f07c6003431d84d30149011602292bb0bea017c022802903e2006c2b4863b04de009410f93310016014c1f18a5b0272329450a8a0f1a363134449830b0f75017e0228795005207c400d85690c76000c387900f001a09bc95d93310bea2164005805301f634d444987e909261db2022c795005207c400d85690c76000c022870f04de017c2fa8dfb04da16fc2a18cf100a634d44d083e311263cdc297405f8e1e1e540019037090e28743b3877310161d02022c79518a600a40f885f50e92006c2b4863b10b609bc6fd94a304da16fc2a1805307c6019c297917b0b2e296c09c8bdb18762fd450a80b70e0610c2014c00300520b0c02289110931011616181f1003615a402f805307c619ec01482f900d21eb4439863b24820b5446c80250b7a39643f488931446288476b8d1b00890b0e0f880690c760b0c207ca2118fa04e2161c2c30bc607c400d856900be014c1f1867b081d134e2a2863b0c2230a4575440fa4822b52161c56900be014c1f1854500520be403481f1003618ec00180330c223d1464284d280bf00a40f8801b0ad2002c1618a21081e138c33d882100bd138e2f1801b24823dca207c02900360b0c51085f51ed500a62b48821005102ee61c8c428053000c7a283e3000624440f8801b0c7600a4052c67b15ce2c6436b8e3c805307c400d83e30cf6000c48880690f5a18ec137886d0b7a178c0528aeb00522d0a052c5450c7615a44608ab71446288468d8e1f0dfa274a034c1f1003615a4001900f1e8a02ec03480a5081e0f8a052d21f014a3d2a207c003201e18ec33d8ab71442289c63e89c11bee38f41c184e315cd01a60018f4503e2006c2b4863b15d62c642e6826f243e31dc07d85f500d22d0a05dc1f1003615a431d84990f420f8c2a2867b0c222bac20785cd0176265416d8bf5189a2794333c7af1125184631d86bb1b11126617c801b03e218ec2fa8c511b120cfc5078d2b15dd07c63d38c5503e238245c242b585ca1bc409641f1912207c45bf88f703e215a490f871d15e64cc41f18cd316c9) (ReplayFast.packedGroup 6 0x23a407cd6b0ddd20361f6846b0be22eb45538cec9007520c5e540ab8156056a209c3850825000e001906289c7000c2714499800612623f2c00317d11f26001901e8113000c044446d800611b20f2c00303c9039e00180e689af000c26b47ad8006245220bc003082d1ea600190c08f4f000c40d47a180062b2a04fc003013d161e00185868ea3000c9a547458006412a370c00327691b060018f7a8d07000c6fa46818006360a33bc003272d18a600191be8c1b000c45545fb80064f722fac003270d17be0018a8e8bd7000c58845d980062e022e3c00314c514e60018b4c8a5f000c46f449b80062e5220dc00316d510560018b9a87f7000c5ae43c380062c9a1d6c00315f10eae0018b8e869b000c5c443438c76484c43d42f78c0e18340bf920c85632ca43158b2084df000c0b18a8e849f0e6c0d38e5c832f3ed42a58099210224cc4a486088283000c9b341138a963f6207dcc251e622cd207bc7ab007a17dc8a240b780064e4a052c00316d62cec5378af8805b000c016808f16d6152c0448b951f56181a045c003172a2ffc5c440259002021200ec00314c62cec09581270ebd006e1d582651839003693e84f722b239e498291f324c5002e0aa94028007382400e80030ea202dc04580a51c76050468980b7001a2d4c00d802500162d5c6588a21003e09bc58d40a58116487c07d801b003a00940058113233e05047d6800d12a63eda045d2bb0039021e44c804c803b021c7e8802500160074689821f02260504006801d29c6021c438801b022605042ec80a4810f0074043808b0a5e0f0a052c01d1a26009400585f51e9603dc7b5408b9a26022c00e80a48117475c043c1130282003400e80871a260094005885b1636487c1278b41011e0ac43b081970bf622fc0898141001a467404542b18cf6448a00ec0031a1e0072157c02d011d007600e808f069a0aba00ec26f1a26000c559801c855f17fc1378d13004a000c3418ead18e231dc57685bd01f63eec6a6419782820034a57411199463c5c23f81971855013602686290c1503e63e085eb0f7d0116423804481ef007c51040879a2650bc04340a5804a3682043cd13168e53a468986c115e501a651188ff1be1009637081130282003401280f680a704445f84025869a044c043814101f200941578053011e02946a4801b1e2a380472f824f05ee01a2157c0f900a6023c05282af24520ac45a98b570226093c1ae8d1115d90ac60068141103a204a157c0f9004a021c1ff801b069a510a07cc08707fe0294012885b01f21d14a2282ae81f31d1405281130282344c2fa80870e36296c07c86ff07fe475c00d94e507aa348c90a8e0d06ee288c2f786250c7e1904047839707323b1c2ac8585089e1174158872f0e520714010877d11dd083e340826081f3000c8b48025010e044c0a087c9014a000c33b8b7f01f2006c1ea8e0d06ee0ccc047839715ee2e8c59240f982260504052802516d200b445f820f07f5021e07c885b010e0abe8eb876081f3216c043876101f200340a0881d1d1a00349bf814081f3216c043876116b20d0c052802d24523eec5ab8b5301f6000c12788d11d25021e20a808701f220c452d40f994b600341ea8891004a3c5402980a50006344c80793310759021e1ff83d50a72288463e8a231c66003401280a5055e2edc04380f900a62d545258b5b16a64da443b8879240e3c340ef863707320b9c3af40f987fe0f5429c82af004a000c4188ead26f5021e0068891014a00940018f1528ae43ac20d849b05da171c55792d7011e1564043884b182603e43888e108a7300344488025014a22549b88ad528ae106c2fa42af944231f400683d511220094052887710f205641cc82af00a63c545aa8a4b16a64da40ef8635097e481c017851e855f17bc157449b81aa069429c42af8ef20aba052cf3d18ee4aec9e88c770936006c01280a5218e4aeca1b849b00361fac052d2bb0f423cf4089814114b6126c00d8c77004a3fa43d387a9014a2c0a3d4c7a7022605043d08f3d14b6009424d801b18ee3fa41ea8e3f212622540ef8a3b0c4a288c51084d923ce0ca47638c7d13c2113c43c919b0f821cbc0ac81c711dd1e9e95d802518ee50e23d0cf3d0226050452d800d004a126c00d8c7700a63c545aa8b5917fa510c8b88b568bf30e6c4c8875f0c0d177e072878e804b29cc012834d801a10521a1c81d29bd00961a6802511b2415a012c053011e03ec5a9826f16360b6c0898d13004a05045ab8fbb26622bb41a188f30f1e25a44d042f7a452006c1ea82f7001a16f42ef85f916a60d0c4d5479b9682189c5a3479589f6238a3c7c54b1b1a168220ac113028102963be84150149030606083068ecf002c59d476180362e5a3afc4bf097224e23a0c2d105311cb623e920e8e43069439c90a28e2f175c8414309908e328c1848cc6880b22e420243b18e2e0ec238ec44f0bf91c26388872c80bf017c260462f8c5e1102007c8d307520fa4007917f115e3244823880f1e811c0e45e87e5117a310237bc61329051bc61d193e88daf223c5dc41bf90aa231c0df88fb100247620dfc8c710aa476c0df46ad840a4232317c88f112518468768446889b117422645ed94b630920ddc53f0bba06ea291c0cd25ee144a286c9e10f89137e29f879d10650db616a836c89ab14fc3ce882a8993)) (q (ReplayFast.packedGroup 6 0xaae38d8751010e1d9c2ec80930ec219ec29c87cd0f961f1c1e78357034e0aac1ec8583131e17643b0852d19910aae29c85d9034e1d8433d85c7113628845138a29132227043c486cd0b7a222c2ec87610cf605c409181850c12037c2a0854b0836215c2da82ab0b6d0d5e3e383cf0cf614e42e3847d0b860f6444d8a2713820b020dec71b0ea20fec04387670bb2024c3b0867b0f8e1ec40de83570c160f3e3128bf901fd0d5e2ec85391322288455b41bd8f62024c3b080030e361d441fd80870ece1b0408f85d90ec219ec1fd87c7112e28844c880ff17f2189477586071142152c1e885af083503fe34083c2810f176404987610a7206f404987610a720f4c1a985d90cf61c6c3a887cd0f961bfc2e387c712be26441e780870f720fcc24686250c0622341c18362810f024c3b0853907a6176433d85c70f961f341e789e113220d4c38d87510dfe1f1c3e283ef04ba097c312862d010e0134446847d085204a41ab85c301fe13fc8a684d1092d0f3e4c8895f0cf61fc43f987b30f620f3c316847d0b8604a4307883b06cd123630485a1229d0fce41d860506cd0fbe3e2860704be154404343cf8fe21fcc3d8860b0252049c49642dd8812097404040ff8ec214e43b383d30f9a1f2c37f85d90b8e0f0c16e80ff079e257c1af8e2f0f6618048a743cf8ec214e43b381bd0bb10aae246867081ff0f4c07f81bd9442377a07fc2dd12be26441af8e2f046e097c2a8889881271c6c3a888b901260fec64184e281271c6c3a888b90f8e15a404985bd082a161c42a81bf01fe364445788fb055620b43d5814081ff22e426781bf10aa200447d8085028245fc078803d0316046a049c5d9055e189c38d85450ea222e43e687cb0dfe171c0de87e910021fe43ff80930756021420d8d850d6e06fc269917f0a721d9c26b83cb1326497c41e893113a21c8c2298967135e335c786850f113203fc4bd41bd917206f433a8d91011106f62ec82af0c4e151445c87cd0f961bfc2e387c7037a106c6c281bf07de22bc52f876707e6197c7e789bd204106f6157856911721f1c7018dd302da19a4279882b0f560f3c2fa40938bb20abc31385bf0f9a1f2c37f8591011220043ff8085037a0abc2a585c718ae26444c9865f1b9a15c488c82d90ece024c484811f038a0fc20dec71b10021ffc04285d9055e189c2df854b0ea21f3437f85910112171c4d089bd032e06f43918ddb24be265416c896f0c0e446408f85a1001e0fc429c81c523921d7a2d0c76705d200720dec7f907560abc2ec85bf0b2202244d08f4f08ea152c2d0868913a21fa437f85c7037a1d5a1e7c2af0a9622e43e687cb0dfe164404485d90b8e1f1c97f8c21256222241fd85390c4a0e0c1d787670cbe26f46a784d7079d197e4c8865f097e181a32fc9911326446417488988b2f1e2c3878487135a313a221c1a702e909c6159827087830f0432f85968783110c1e087dd02dd15ee4c882131f8a0b9c3af82f687d70fac3f244938e1a1c2c62b89911b9a376c16191190122198a1f5c3eb118e0f0c91787c905aa00f43d58d531bf237f49108293083d0fae1f5879d116620fc0df84930af522ce3ce83c3116648bc3e488c105aa200441148c18f3a231c3e482d517a6354c7a387d9244208c2459c79d118e0fac42987f9145a216c910849311650fae1e183eb0a6748bc1b587c887d70f0c91783eb191614cc910449387861f940d788c7245e1f2416a8809092522fe2a28e431bed22f619a86c3866217aa35fc7910ac60842022c70f0089178e117888480a32d0c0288b410a86382a147c2e3051d019e345806685ef20ec17b424f8c82093a0cfc7930bc504462eb811081c7067c071410f8f16043a0f0c05703c1028e02b80a2868b0d140b142f190860bc20fac84703e9003e0df800e8bff17fc361466f8bfe19ba338c5ff0d7d19ae2ff86708cd317fc33540158bfe00520a1c5ff028518862ff8668899b17fc26644d18bfe13420a2c5ff0289023e310808e8c37186c047461d8c3a023a09fc13f011d1946328808e8cab195404746598cb2023a30ac615011d04de09b808e827b04f404746178c2e023a329c653011d131e263808e8caf195c04746af8d5e023a34fc69f011d1a6e34d808e8d331a64047464f8c9e023a326c64d011d192e325808e8c93192404746ab8d56023a262c4c5011d22c651a808e8abf157c04745598ab2023a147c83b1209019e2a58066842f179410b4111851e04423f1c54511611a363f1900c81c71a3407142118066084204ac8dd0129043e0aa810e83c305b40f048aba77a0d32051c2970145213613183fa8d6716fc520406d8bd201b22f9c79f0d65137626e897285871514161457b918e213228cc05b0be50d162fb834480ff299403f44ab8a3212aa0f4c3af0af5008601081e881531e4405440c38f32030a1b4c02306d107d638781f4826317dc09848a180b64b62331c02311d5003e331800e8d7b1e4435e40278e26009a323c8c70c8d21c62eb8ad090db1fec59e48699082325a433c04b1805197e2f8865e90b71fec4fa48598f4a4c9a162c05b058909be13784148e2f155c38b45cd8ff21732330c8570cc120c666e8d3681bb1c3c06e405180a214e2251c4a30ecd20869ad834c903f3c3c1fd481da6de1d8240dca9f0699204e69d85c68c3f187c04746238c46) (ReplayFast.packedGroup 6 0x28844ac8e3313c2069c9238327196e1de43be80df08e217ac0be80b70fca179401e811b17f233348ae85b2834f1d842ec86850a8e152400183ab0ece171c11182250bd61cdc30c8441128618f40e58bf70a121404569877902fa14e40d38cc882fb234c16a92c11b6103862a1841b0a8e15243e386ff025a1f342ec85c702fa1a1c44e8a2113c203841128619098503862ec8687113a288c4ac8171248e0c9c3be80df01c217ac1d685e5007a086486c417d825a171c3cb93bb0a86151c3e586ff196e3794392847912f625f44c0873d0b06130412d8bf71206279a0bdc0930ec203fc1d5871b0ea2004437f87c71262288c61887610ece05ec1ea853882f7234c7a0412d8bb219ec86240ff8e361d440088767010e15a404987610dfe17643a480ff0cf615140bd8857025a161c09288451092158c3c8848700663e2442d877318021fa4086914f00fe0ea4360412d8bb2151437f910b0c4e15143b0867b0f9a1f2c37f85c70ae624c44d79119029615fc4938545126226bc511860722321ec4048812d02fa22720bdc5d90c4e15143b0867b0ad21f3437f85c7083610544cc878f1262264c4f8883d24be26bc51189a1132a1c9c3039119032e15cc3d887b9086205ec0a5889d12060a8c1b740ff8e36021c2b480930ec21d443e687cb0dfe17642e387c701fe106c04484150a8624c44df8a23043214e465c91c90c5d03fe38d875100221d9c3e380ff0037157c42b8bf905da159442586590cae1c5402e813f1142006c602824514ad03fe38d87510f8e03fc10cc8d3045107be46993cc824b15a42c381218f220842008c71b010e024c3b087510f9a1f2c37f85d90b8e1f1c16f80110cea022433d86870d0a08641e183db024a255413681210b86097449886ff0a92151c0f780490afe26144938dbf025e0aac4f341ef8a8e152437f838f20ee0d7c0f78963000e242c4c28dbe824325541c6847d024241dc0f7873c84db255437f87f3126241442a4826c824b0f0c2af85c712c2278c092835f06560e3c45441258786157c1a985c704ba097c2e1847d028e0e3c33b811f024a187431187ad0cae10a402e84cb213614549d080fe86570d9c3e2811f096e188a136c5c70b861eb423e81ef20ed08663b085d90d0a1a1c33d82df0dfe171c136853907a6029c1d580031862288c510893120a2257c4f085490432097412f87ac84330d7c6df83890acd029e3b085390112176433d855f0cea1c6c42b80a71946122c2dd821913fa03c405b42198916215c71087931179029e2af8a5710ae157c42587150aca029c602861d14ee196432b914d12f20172008c71b0ea2024c04382df0022086216ec0b31545091635786ab010908a644488870cae2672090c0bd1dae25542bb872720ed00463a487610f9a1f2c37f85c70f8e0f6c12283c300220b7412e87b3229e22742a485430e7a1cdc5118a21123a24f4220895912be0e3c77a832d0656048411480eb064d0b7600883c307b61bfc2e383cf07b222743f482dd0f910f665118a2120a2257c81585c906be0e3c22043cf87b60d4c29c84131ee500461e183db0dfe171c000825f03de3edc2a280110f920b741b9c3290a710b76469847a80231fa44fe889d02e2288c510895512be41dc0088366848b1f343e586ff0f8e091412f8fb707b617642a1841b04da3dac29c8a21144e257c4e0833106be17ac1c1888d0c4a38f401983ac848b0f6c3e382450fe21fcc3d98fb70b8e15242a387370c321104136886f0a720e2453d42458ad217642e3914f113a15042a18737144e09b420d8441138214e442b91c90aca1afc2c342198f8e1f2c3e6871b0ea2024c04382df0ec21bfc2ec85c70756000c12283db14462884514914f1c66257c47c821905f209b429c8e3f06e60d5c39e8737129a11041c481a705ba0d7a1abc25f06ad0dce3928f0d11cd086637f8245144625541ed914f14521f343e585c707860cac2f583730e6e110483b832d0e4a0eb49238219049a1f921b9c6ff04be07bc1abc225120501862a286271262453c4d783dd07be018430342df86a6135a043c71b0ea20fec64180868557259c1b3412389ae456a043c71b0ea20fec04987c7010e048c15580b701a61f92155c7610a72194c44683830ab216342c482df0ece0f4c15542dfa06213ac5ce861d28563e940af8dc68557194c2ac808f08da047c94888968247194c446855917f20ecc09181bd875a17c465a41238a720cfc1e140878e361d441fd80930f8e021c09181bd030a0a6c04283fb0ece0eb43f28bf9075e0bb45178eeb050e01fa0dec767030a0eb41fd93610fca2fe41d782ed145e1f7c8fc418581fa02da091c1bd0e361d441fd80870ece176404987610cf614e43e687cb0dfe171c3e38123097a224c5118a2112aa27843e281850c4a18b44468bf90afe156c1c183c312322514130800105be071c4b88306830b1d9c25e84ff0cf6224c510899113c2181c30587c50a82152c08f825308360dcc1d984cd06fe211c179847f0899048e0de83fb010e1d9c2ec80930ec219ec29c871b0ea21f343e585c70f8e0aac1d58ca71442289c5148991138223e41ab8789079e3324396852d130e262c2d289a7024618242a585d307b203840c243cf834e068c49643578a72171c312862d111a2fe42ad847d07060f0c4a785c307b2068c204832b0101))))) (q (q (q (ReplayFast.packedGroup 6 0x96c2c9847711ca0eb2000c49b0f8e164400083ed08d61e7498f816f0bae1c5c01f8517108e1c4c0d284c90da900061d5870506a615a42e387c706821e7c1e181bd05e60004002808d027e083c5118a21040624c2107c559112630c433a83cb0c3a0dec32892a084071c143e787d118fa27847ab80af0afe24fc2aa843708662e7a002c7131c6900061e187cf0fa215a42e387c713a231f47e28f57040602bc00080051251080e5f28a2511261a1c5188c3113a227843828353041e080c21b87c4841f156438283530b8e27445f28c7d13c228944498c31146219d434382030f8a36fc25b89850c3601241368f570785080e14f820e829f0eac24d834d0bb21f1c3158f2b144231f443d8fc50e0e0e0c2a0854b0aa6106c101846b263e05bc2eb82df029e1612101c3ab1e56288463e8a231c661c141a685c70f8e0d043cf83c31eae02bc17085c9135207140de820304760d343c285d7088a30f2101d0af0e2d06f638884650e7d026e0f48011069a026c4698528813700441a6809b040607a43e3821f0ab222341dc899d037a0cb41e1421f8406004404385d90cf60d3461b854b074a106a101c76700220d34101889105f6087a0f4c011030b0d343e38185034f0fb41d6409b80f60eaa043c09b075a069c29c8087069217aa0e4cc4f0111021e0e4876101360eb40d38539107600441a685d90b8e1f1c0f487d10f9e1e7c04383fb0b0e0cfc31d83c301ba082c1d58747089e15c44ca8c571dae31344de8a151ff222ec618408780220d343cf87c709ae021c15ac20b1a0e1c843a341e980220d3424d82b503d2021a155c659002907a604d858707f6004424d81c9034e20ec1a687c701ba082c1d584d70ec22fe4767862501661b042b98bd11861072604d82d900220d343e384d705b60f0c0e4820b0556126c0f48bf9075e12c4767935519360364a29805b09410aae16d83c300220d340e4820b05ce0b9417184d7055e026c0d38539107617642e387c70c561e7c6838747089e1c841fd8587055615c20e4c01105b60f0c26b82e705ca0b8c0d3809b03920abc29c82d9069a1f1c17e849b05be176431587cf0fa20eb40d4883b1072171c1fd85870556387c52489bd017221ac0ba42fd83d20ebc17bc313062203640bd42df8aae175c23590e523d22a9c1018e1d00b619ba0e4c2af01360eb40d3853900220d342ec841b0392236c1fd41c98bb214e41d6841b03920ad626b81e9010d072615781c90935026e04d83fb00220d343e383ec84d305542f541798ac616d413486f682671c3c3c588570ed6287424381788137026c2b48415034e0b64008834d0f8e03fc81e88570b2d03fe29c80bf8fca03d445e409b834e20e416c8011069a17642e387c7013602fc3b080ff093604cc31284e70c4e18f42af888d03da0eac00181d90d8209e41c1855f186228844af89e10f8a12dc047811f06c61d9c1d787e48267004407f849b017e1d8404d81a705b20d342ec86c1026626546268c31112e0eac33d82178abe07b2099c83b0ae60bf41e18be1075e135a07fc0bf0136069c00887c70fa21f3c1b985d90c761d8416c834d078604cc1d580030d8203fc73185eb0706399a07fc7610d820b9411180ff186104ce81e82050ed502fe26b80110bb2069c29c80bf05b60f0c15780fd0b8e24344de856910e61884313809b10760b641a687c706a60b9417382ab149215c4059844f23d21584a418563016204cc42a84d3056a229410b42b5a3d2158c2b082af094e017415a86750d6a1b1c2688850856b215410b42ab8fa2265476b896f142a3a9c057875f12420bda05fc1a70a7200441a6849b010e0b6426b83af1cce1b0a04dc1a70a7220ec41c80110bb2106c04480bf0ec20abc313809b1dae346c2b8819709ca305c172866281370abc313883b135e26fc30486072392353c25f84d70136171c1a982b4817f02fc16d83c30022106c0d385390bb2365c24d8089083614e441d85d90f8e135c5fc82ab0c4a469469589ba8557346c2cf85031dae2fe43128571182e1372151c2a50a0d0a1e27084e709ca46946798ee083b301244f587d6817f022420d81a70a7217642e387d10f9e093c024857f0a3e263c48c82db0c76093c07e85c705ce00bc05f8dcd1a2e315c23989bd0a5a1b1a0d3c4d705b60f0c008834d034e33fc10683a305b20c4c78e81d91a7a2182136c6510caa017410686d904ce4f04384806e82371de43c3811a84ab19ec0a941a7875a00441a684d705b60f0c78e817d866e17aa0b5d45305dd03fe41d8a2314423b5c7198c7d0ae615c465b887b0856129206fc4b70c35024e09f86170e22212a008c7c70e361d4406f801111a6307c043c2db0785004606f82db00220f0a00ac65700b9004600887670e361d443e38bf90c4a0ebc049808701be1b042b482d906220c4c0b580e102f6036407f805d0cae050c00a80c482f71b8c60e40ff85ce0b9416c831301660c4429c856910761d842ec85c7040e0a1c10085eb0322031414d84290dda03fc5118ed71c662f842bb84150e461afc08dcec9075503fe5e68cab0b85038603a851d00fd037e38d875100221d9c04380930ec21f1c07f83ab025a037c1e586c111a60ea40f786590cae095402e40df810e05ec2a1841b01261d8407f8003075600443b3871b0ea21f343e585d90f8e0384342889d1446) (q (ReplayFast.packedGroup 6 0x448dc875080230f04000c02107561c140008761055e021c0088061022e06fc05e411780021d840308117037e022208bc0010ec20abc03081170a9606fc20d412f824e04a4427411780021d840308011069a1c0c24d87cf0fa2021c01087c7037e0abc2ec849b0c560eac38285c713e224cc50789bb129221ec0168609029a12f439683ed0bde1b1a030c011030a002629c802107561c140008761055e021c008834d0f8e018424d88b9100a39fc0b68669017a134c77283310bd61e7c00440bd8bb20fec31385450756106c0448745082a00c499789bf1332408c23b84dc80c3021c0008761004201841e180010ec20abc010808700220d341fd853907561c1445f838307161d9c1768e671179018615783fb0a720eac3828397117d00c620a925e804300441a6870f00021d8442987c700421e1c81e85cd0ff21cfc3b18491051a20bc11f81ce804300441a680010ec21f1c06e870f10a61e1c81e85cd0ff21cfc10282330ec60aa424f400180220d343e380610e1e00c41e180010266081481d40018022021c00083fb00c200c41e181170ece04bc3e3834d0126008405e816f0111068e38787870b5a1cfa05ec0bd02df1e2c17841338022021c00083fb00c200c41e181170ece04bc3e3834d0126072462780bd8f8e1c7420d85431bb602f44ca412f869a17642e387c70c4a18ec24d942b111a0c241dc853907a640f410e820512be313c5108acf0835045e00880310786018400083fb069a17643e382ed207a081409781170c4a18ec5fc849a825f150c627841a822f0044018834d00c21c3c3e387870e7e113c1e1903d040a0bb4000809307f6021c2b88995189e022405e40938b0e04cc20a403180c200441a687870e1e021c00080210bd6024c3b3811710ae00c42a08a2b025d00c61a687870e1e17ac08b88570bb200c433d8a2b0abe04be179884a806317ac08b83fb0bb202f44ca80311446288449889910f6a04bc1a683fb0bb2365430383ad0abe0fd2018c34d0062224a08bc3fb0bb2171c20d8089082a150c14380bd137604bc08b830f0d8e41fc151412f8f8e189431d849b03de0cf429c40bd989a199c4f8409386b60086008834d00c2024c3e38001010e02f41e5878d0e1e0f6c3b3873f1a7a117c9508020817b1f1c1a6808101ba0f0c1fd85d9017a18ec09781178bb2171c20d8089022d04be2ec863b05aa0d343e380dd07861e3438789b7010a00c4731838307221d9c1f39383025b0cb41d640bd869a1e34387849b11a6218a049c7c700220d34030853901ba0ca41e140818f1a1c3c3fe822f059619b441784910e7d018600083fb1122021c008834d0bb21f1c1d5800300c204b40408093029e02f424d852f0c7605bc16581a3025d05be2ec83fb1122000c1d5814f069a04b405e849b03ba1e7c31d852f1b620b44135816f03470e0c0d141dd869a18ec44887131a0e076634181a282df22440b781a38d82398a0b7c68305da0642097c79f106a36c441682b905660df41bc8137108e35d42f940bd8abe1c140f4879f000a02f433a8245194e0b2c51089e1025e05bc32c86571106017410482650e8105be446808f076612dc43284e90f8a0bcc417825305720e02097c615027e22343888a11076502f63cf8005017a04dc09f871110ca1cfc2f984f70c3502f63cf861d0c46196432b88650996426c02e851505a20772049c7c700220d34043800100c204b404083ab0e0a000c1fd814f0abe02f41d4888d0cb2195c02e820921fa1464122825304ce024c1e583751862188c51084b70a19024e049883f1a09024e682884701260dea05ec011069a021c0008061025a0fec1d580811e3a0f0c11d80030bb2126c38285c7025e28846188a311ea60f842c185a50b8626140578e83073e02f450a8a1712aa4144498890b060e1cf40e38dbe825f1f3c3e885c718fa3f1474180af05c211f439b89a9025e30c45188f5307c2170a097ca231c6605ba040c011069a021c0008061025a000c1d583fb0bb21d9c0408bb9144231f4097849b0c760d042fd412f8f8e0862040c76704761c14448834d0bb2171c3e38539041e2ee44398a23144228a4828893112be278447c808107060e1413f8389111a0f0c32c8657041601743a081d904a6410a040c3db0a920d7c1b0825d04f2097c39b8619129627a449280810fae102402381a3025d087643987c70c4a139c31e888d07060d7c13c81d8841f126c31d87a0825b0eac09683fa80c301840a041e9a532222432b83b2829f106c04490c280c300441a680610ece026e2f583370f920eb41d182ed10c20c4c1458d3c80c317ac1d58705000600041fd80870bb2171c3e3806107b6050410c849b0c763f947318bb9283e0e54514823d015e0d5c39b40618e0a171c2a2867b0c4e24c441e914f00c226bc1ef83dd04fa09e488c8607025612fc25e824712061eb2000c011069a1f1c0f4809b00021d9c03d80030936053c1a083c3034f007c90d414f8bd60cdc0d3400180220d3403d800080430bcc3c3870f0be6001420040018136126c0f48011069a021c2ec83ab0006053c000841b011200849998f1d040705f41d640219952288463e8a231c661f3c3e8834d0b8e1f1c1e18f570eee30dc05782e111da26a4010816f8f0a3c32010c54f1952289c4e08a231c66288438285c7004208744838cb707da) (ReplayFast.packedGroup 6 0x1d4415782ed0d821d841a9801107f6171c1c191f30a7a023c23485fd23d213f403083ab000622c42638fe51cc604fc1728645070218740578caf022f24fc05ec29b04c1023e8f9853d055e1d84129837100c213ac047861f108a22c434f869b040a076c99e40618bfa13f41d58003096e1c1475d8c30804f1f1c000802100b2026c24d8751055e1b043b0801107f6171c05e864505c2009c12980610bfa47a41d5800311621c147f28c31005e288421489e1029a1f1425b808e80c30abc01382ed0d82045c0a68d5b1cd24d846578060829b0bb409f82050621045e15787610b8e10a4388843f087a10ec0178d07011e3f94086813d07561e1c442402785da0abc36087610b8e0de403f837f26c2009c09f8429005e3f941d587870bfa10ec6ee40bd8f8e0004010805901361d4417682af017a045c1bc807f06fe4d84013812f826e04fc02e84c70a7a118c27e4117817a1f1c000802100b2026c3a882ed04a6045c81e85fd03aa05ec09b8cbf027d045e02c82af09361b0429c876100220fec2e38116817b1f1c000802100b2026c24d82af0ea20bb436085390ec200441fd85c7017a083414c903d04a6045e1d580030e0a3f946188e6305ca0b9c5118a2107363b5c4f080af0aee1f144bf85c9097645ca04dc64d17f1016604d8059093600046b887e4817b0a1416381908137008402c849b00021f1c1d488d5111102064fc808480b302040108a5b00b2026a046c53f1d1502060a0805980b21d8452d802100021f1c3cf808d083602f4001870f01ba02044db83c3010a0ca408b8538817b023420d8a5b0f3e01643b0801107f618c401080010f8e02f438780dd010226dc04281d9022f1e7c46e82d50362337c50940bd80b200441fd86310a8a00841a980010f8e0eac6dd87610fa2171c29c86c11cc622541cd8a21015e24842bd408d94b61e7c02c876100220fec31887d10a8a008400085c70f8e1a2c05e811707561c1409783c31a0e3c7400287110a721b04046914f112a398c17285f9144104be34586310a8a0b6c1948a39229e14e41d683cb06d5045e3b0868b07f618c42a287c701ba0f0c16d8a39075a045c30387b5229e0f2c1b586c0822f264451091c2817b01643b0801107f618c452d85450f8e000c3d787b101ba181c1e18d39135d016652d80010f8e231402c87e909a9016601080010ade20fc462801114b61f1c02c82db0786342405e88c507d22eec1d18325059e036417784a71dda135205ec2db07861f1c3ce906f0a7e340a02cc7d307561c142b783fb0c62151424c89f113a2265402c853906520f0c68488bc80b31f4c1d588c509a6106c1fd83e9025e0dac1a083ad22820f0a010c01107f600042e387c70ece135c05e81c90ea2126c02c82af004218c42a283ab0e0a126449989d11292045c09782d5068237141e186e1065a0dac1d6412f87f60abc2a288dd0bd6088c639875b0ef211c429f84d509563e443ff844f1916021492f93eb0362309c31441178fda1fbc3d8812f258501660e4849b0f9e1f4426b876700220fec2e3876107b60164318816f1446045c1ca8bb91ed632ac05787f30d22169202cc7610392126c3a880bd09ae1d9c00880010f8e01640e787871ae605c4385870d0f5e1edc387878707b62ee41fd85c70f8e288c5108ed712be0d9c1af814d10ea1cfc057844f0b9202442bb417182e2171c41e893112ce288c0c283db06ce0d7c0a686d7015d073e02c815f8ece1d841ed84d71fca0eaa096d2bd0a7a394202cc00100220fec2a1841b0d3220dc2a087670ec20f6c0e4849b0ea202f426b85c70f8e04b402c883f10ae000c0af861b0c3a12dc08f81dd039e051c057873704be0d9c8e987c4839f3dd40e741dd8a7a13ac728873f075a1e7c0be41cfa09e17cc2d985eb0bc205b619b83ac82bf192c327805d0be60b4c2f583371a8e0eb202cc54308361a642a088dd00b2188c30e864b0c9e017482782d30b7616c46ab85e10dca52ac84d911680b3150c20d86990a8223740ee8059036e193c379861b0bc2413ca03412d87f6150c20d86990a821d9c1ed8383025a047c0af8f7506c22584719816d039e16d41e185e105ea080a0b6c83f1a7a01742f98293041104b634c87670936188c30e864b02da4af482783c707860a4c00f89d1025a20fc2f98209981607a608d85ea825b04b42d841cf9eea16d4096c5e10259072605e800111ba135c3b3801107f61f1c0e4834d0f52073c11441dd9eea31a20e7c7c7039e15140ee41cf87b6073a0eec931144620f44b387cd0f96171c3e381dd06ce0d7c0a68129070611046e986d70ec107763e38185039f1d846b883c3065a0eb429f85f7148506164988a230309072605e8a1f000106163d98bb882df151482889310e1a1edc3da889912c9045e4b08a23022d02f63f28001017a35c43a8411786c20d7c09481270f660974220889d0d1e169205ec7670a720f3426b801107f600042e387c7022e40f41d580bd0e0a17ac3cf8d071ae234240028747108a211c388849b089e0e2c0b782af118a0eec31885450a0a039c4988675132a2584a6988ad0aee0d8462f82dc82df14e424d838b07561c141e68761000630c46bc88bf14462884312874512be1a641b08133823e187208bc539041622f205ec3310a71021e3cf82b480c3271c30f40218f0e396a008c0010f8e))) (q (q (ReplayFast.packedGroup 6 0x16ac90c891f01d5018e1f087f7044e1c6200bc7c90fca0b5400283c3003e01841aa80370f5605c41268063012a17644118df9105e51ec11594bf118e234c0b7853b103a126c00b92730002000c5fe81a70ece0df41bc813f108604d4309881f0cea3ef200bc7ab10b2203402e81b3002d027638283aa812b06b40784083812a2882002c7c9000a007c03087e5006f030c03b816e800b0cbc59280050706007c03087c90fca0b5401b87790ef6208401e817110b2208c36e882f0366146a01bc7c9065e0fac5958005070601843f282d51a8e2c84592945f006e393440f811310bd00de50389ff17ca3134668831f1129001619783eb16560014875809d0f92018404187e4800b053408e8779013a1f2419783eb1656007c03081331652051c63e895f10f6189415880371126288c6598149037a0014063824a8293217419780610f921f944108ded164a020e01e85f10d7a030a01bc09d0ab21de43e4832f07d62cac00f80610cea020c30e85db023e3bd458b814910421dec01b41498ab206f4002805a828f0cbc59087790f920fac595801f00c228045108bb911262c5c33a808321be19ec2ed8147037a00141799483027e031c058414790ba1de419780610f9220846f68037806e2c92099c09d19061f9208ec1330fca04744ff8c4d065e0fac5958895079614ca099c11d13fe313404e832f07d62cac00f87e516422ee458b813316520ea44468f790ca504ce197811d13fe31341f58b2b1642280463e8a3f10f221ec44a88931ea619041f08685109d047604e885f029a044e3e487e505aa01842e287ab049a04d46fc81d32906031ca8c40ef91a603460b88062813b207c3e4832f07d62cac00f806101fa1f941ff82d5013a351c59085cb01a22ca431d887b142a283c50c8cb3189a270442f8ff90ef203bc58b8113083a0674368852b02e220ba089c7c90fca007c03084c907ce05ba077c87b141e31347a98a19138225741ed82e31af23bd41af87e9054220bc2d2852b12561b440a481aa81a30b546a38b2107d62cac4699465084e18940ce841104521b6c58b409d903e0cbc1f58b2b0fca053459085cb013a2ca44ce83a9162e0f6c068877910be34b45008675010619ec4af855f0cae04cc77a40d18fca234c3e482d519c1027640f832f029a2c842e587c907d62cac3f282d5003e018431d887b142a283c50c8cb3189a270442f8779013a020c33d855f024205c4411806300f2106400b409d912637cc363401f80c21f243f2801f05aa0272060c113083500de42b80ef006e16d204ec03d0f5637f414a8250812b3f6c65e8c7d13260e7443c94491eae1534024830312ee115c397401f813a1f2400f832f07d62cac91780950fca030c875409d803e48bc3e4809d101a207a04ec01f065e1f2491787e5013a1f243d2801f065e1f241f58b2b07b62c5c91780950fca00f416a8ced0186208c0d983a70db9005e2f2803d039e03c408e8085002e05a436e409d87d62cac3e382d50fb22ca444a9093144218ec63e8b2110f20e0c6a3401f812a1c6c3e487e507860b6c19683ad0336207416a87d919da1f6c24d81b303b6051c1d685c70f8e08ec06884c90ece007c1c88e6b25f62f0c5108377142a05fc12c825f04ba225465589550b4a170c3de8913126a24c40fd873d013a0302068c1b305aa1f1c20e842506d60e0c1d3880b10f20ddc3b38a0f0cea02245e18c4d01a2094c44a80850dbe000a078c0f1039f179466d419b8fb21f9404a86e10f920b543ed88c7046103460d6938301e20a5c9b6819a812b1f1c3e487e505aa1e7c3ec8ced0fb6073c06881d5078617641968095075907563e487e505aa48bc19780951641034640e87c90f3e1f9416a807903aa48bc1978b2901a2072441140d18fca06cc40e807900ee2c740ec8a2118fa21dc43c8de90c4a0e0c40f80d1083a0ff496b813683b3333c65883cb162e4a8420e41d58786126c16d832d075a06cc0ea81db03b21aac0e483ab000630c438290931442077c312801f096e187c09b876683b70f2c1ed841d25421d9a0ecc6c50112106c44b837714420e0c182839118fa1acc3b3887707f604dc31280d083ab19ec5fe80030f76072420d41cf918e354a012c8c705aa47ec501802483931c3c4db41c58bc215720c2c6250c35005e451801682e309343d582d5056e208c3fd80c282df1eac16a80790a6a3464411414da45e1f243f2853327d600d42f3824c80c348bc306405b827e187202bc05b00ae19aa02cc64b0c9e0172010c1b113f9004646e836c800300043e3802100b20044013806107461e740a6812f8c96193c5e4812e829b1e7446e809b0a7e135441a82ad010a1a6c290861b1fde22c2030c0110002008401387c700c104be46e8a03106a132437440af8f3e07a204dc8dd0d3e06c4988408f8a6e1a6c37a4061878623743e4832d0f3e0b541d68a0309920daa013c01100b2008400087c70ea219340f740118fca016401080010f8e0bb404d87510022192c32791f307ee0172008c7c70002008402c809b0ea20abc24d82ed0d8214e43b0801107f6171c01385410a86106c34c81ed0c3a186c1d580031862288c5108e3318fa3a9c0578737038a3c3409f877910c9009e3e380010042016404d875105da018401380b3062e0bbc106812f02f501863e380010042016404d849b0fa2) (ReplayFast.packedGroup 6 0x462481140bf875e0bb42d483130622031428e80d7189247e200dc01b026635c410440a789ee1d4a04cc4050011006e00d81d92571006e9628009117202446b88009055e1bfc00d8545066a2cb419c82e31606382c0c0877b1695024695883af05da07ec66e935502c205ea00ac83b1c1e00ba004c099002a1f640ee81330012024c07f8586801302640ee813300120fec2ec80150fb2029c2a286270ec219ec29c85c70d82225c1408a231442289c2278ed71322278410989c10bfa15cc88c82c30c0e353c1d580030122242425e84bf0e0a1f0437682570b8502be31c82fe814f001404c8761014e288c00a8e33015e1f6408e820b1a0e211c05b830b0629029e04c876103ba176429c80150366348c6908003083619d405340ad8a8a31b43138e30814f157c3ec87870bfa085c42b81c9138e029a04cc7e5002a1f6404c83391606341c10583f92571026604c8015017e4ae204cc01501321f92053d01b03ae1c3c3ec861b0c46196432b80ad0be6068a04cc7d901ba047200dc13304c500560ee813302e600243d4801503ba176409983fb0c4e15143b0867b0a72171c36088971f6e233c5108a270ece0f0c4c889e12056084c4e083af05864464303811f097e12f460e86ed04a60b043f987c0802b05cc3b0834d0f520774099800907f614e400d83ab000602640d980151c7e288c510856b1d8e278439791f1038e09d434088e6802b0054053409982e61d8400d800307560d343d481dd0266002404c813307f61d840ee85d90a7206cc0a08e3f144628845138ec713c227048f880b7000a15242e382f9019e1d9c12c825f11ce1cf4397898908aa15b42218368813305cc3b0801b00061ea404c80a787861d847eb81b2813304cc0ee81730ec200243d4801b0756000c00ac761069a14e409981b31c7e288c51085eb1262278416c84d723e20ebc067825306fe04dc06c814d0292005202fc5d90b8e106c044814f009e32a482e80991446288476b8d1b13c23f2c86b91f10f7e11d40e6805e803704cc0b983fb03ba006c20a855f0249006e0b9813307f6006c2a1841b0a82084203fcca3018a0c5200dc00502e6077409980090f52029c03f87610a72348400d81ce80ff001420d876102660fec29c8d211446288468d893113c2435c238876103ba176409983fb1d96026416c87490b8e135c17283af08621e443e187bf04a61fa48fc807f264619b2053c00502e60774053834c835b262c0ba40cf85da0ebc18985b90622033c32b946e834f1bfc3e6821e82e74e340ee8133040a06b410e8335148e2d045a38b490f3615143ae85cb1c9a1bfc6ec8b4b16061f941158c6d1446288451387e31dae24c44c889e1138215c40d38be12232181c36386cb0e460ebc25e852d02e62cb44c3888f01f108ae95c8321063600cc3c78b42843b06b410281dd026628044ff8a09132231344e082a5043a2d045a3879b0586172c36381770a0d08761028e04835b08140ee8133035a0cd45a08b4716922d2c2e58d9a835b0cd45a486ff03ba2d1c0998b410b9608140d68dd925721e4458180330fca00f45a19485239e150c10e8fb7165906b60ee8b4702662d0452389ff189a3dcc7a981ad02fe006c3f2421f83e61caa10ec5b9075e0bb425086570ee20c4a102c133043e1a1434382051fd20cd45238b4116922d2c2e587eb0ef637b45008a0713fe2f946268cd1150e1e5c1914205843a081495c4211823a02dc3c982108037157c0b7801b075e337409b8f5c843f0774461421d83ba048a10cc813149d083e01980b684130cd45a085cb168d0816019811c83f70ebc44441ef8b8207b65b3877b16d107a63f48d3083bb35c400241db8dfe2d620ecc1550239075605b94711179073e51184d7126106ce3608894835b150c08341ab8d3e02120d3c54508aa405a0cdc55f0c35060ea2980d91eb9016e458805a83033af43fc89dd10a622e41de8ebd077632b20bfcd21168505c66908b46828b155c42a85d50d460512099c133000905be42b856482d31dec5c6416587a216ba0a6ccdd17f1052618b8201062e081c53b4147861a01720a2c8f11c8e3a5a09dc557260d04d6263806e816305140584133816e047498283448247022419a85a2823b22f4a0185388227060c0c040f18cfa170a077c3fb0a8a00042e3892f1262453c48589af07be1f0407c8633046d03ae091876681a3121c2ee88570ffa1e4429f8661027629fc43484b3100600fa063c2f90009030e22e84da813b1e7c44f408390ae1da42d8406994b617641a68bf31bd101863d58248806f328c959806e804b212495980cc803f0bbc18980cd1b6a328a00bc631136100163f287c900c2007c00285c707860b6c00b841b004a0abc40e80690bb202740618415101a00dc06888210756234c24d8001010632a2061c005002e01a404485d9004a0abc40e87c90fca0b541e1801f00c200f401b87ab02e2208c068882f11a614ac29d849b0006224c0d38a270ece270495086cf033a1b7204ec005002e01a40448025055e20741e182db003e01843e487e5106e00dc61b83aa80d3007c3e48dbb0fc900963e487e5000a007c030802501de126a012c7c90fca001400f8061004a00dc04e4025800a0f0c16d80170836152c49887e50f92018400f8025103a171c6dd80690bb1009616a88c710121eac012409582ca)) (q (ReplayFast.packedGroup 6 0x193c00287910e1e41bc69e805d036e237404d808f13fa021416684de81a31e444fe8d731e0208c416682d300ba021427c87808043004c01093ec81931e4413280c901a20d2a0bdc00502f601c46dd40fb81f63cc45a3416598fa266a088cafd15e632c457740a7800a0a2403d88570b5e155c2eb8165014e071c08886fb14b6162c27b8a15089e4e8c76381e70e5e22aa025c00508d6034c2f890830b1e03341e4804b05dd0a6600288c50a7e1eac2fb8035007a363c25a843b290a322c70d8dc8852f4c3c002418b8d4623140c54295940231f40dd4293872a21f2148c647037e1712146c0c7166e07ec1d042198432292a0dec00519da29b40de88470e260694289858d0e72304209ac4fd026a1632145c00509de069438b4255818e0952143c00516721dfc1a08b00850b00142ed85108503001459a85d126262ba213ec0050bd2148a0c6c18d10f1081e32290ee8147001434c8289279636ec051805881db031c6fb80ed1491051e002820703fa492c0a341f1800a0b542ea855728963504650853d0cb61e540f881b11a8a4e146f1806082d305a45c94133800a04cc328912e84f7031c5c68b7d10360956315825484c318ec2ec41bb9e6238b45ab418b8a7e06ec130818b24e109e63158b5684db06e4463853f0bee34049f58a4300961a9c6458bbf240109a624989a084b7470c5dc8b30819314fc2ee848701924b7a123ce2b112502b62158cb68023099400880ad06aa00fa056c25b0bba0f043ce853f11ba12cc7118483048e021416680ac84cf23749f581b913f20d2a008c25b0bba0f0446e801105aa004c12381b7095202b2132c1b111ba14fc130c6a51d85096e2ee853f11ba474437781b7069633b4166808c845f08bc603408191ba193c1d3808f0101095e216866281bf31f44f088770f7e189406f40f78a7e03da126c8dd27d606e4680869b0d3e016416280848497237434c93cb0496193c676424b91ba1a649e5808d05a601620a7c14f07f5083e3f48bfc83c3215c561824503c104862af812083c326dc2af84c9010a04f4311861d03c213b410742498002000c3609092846f087411b8ca683a31954328805c8393223c79085a480af07240e840098012015a123c0090cd500b6004802c8117002404541e58012079211ec00924c108de00493508467002468542318012455a115c009093508a60048b4e843f002457d421d80122e42108c0091731083e0048672840b00243f341ff80122e2a0e5cca71d6628840e589f2834723740d141fb8faa21e413d872a83bb31f4876877b0dfa1d5422383db2325076629f80131b82123a0d1c6490d3247820bdc5e90f2214fc0bd81a324960a5c148883313fa06c40ff41d78ff2231c23d41d18f2616bc7548487187e10342f18244839f280463e81c68393175c00485570d1a3aa461f840d180a1e8c2c589fd0ce213dc29a866f22ae20ba0e3c5910b5e175c61f8139180a189435840a78b5e30fc2eb80a6834723743c8817b0a7e422c925418197721f0413b83a0815b06dc056417b8f2217a46808825007e27f435e8f01059a02120b0c53f2249053e00487610bb2126c0448342829b002424d908f0e5d052632189c88257150c84486e724bd042646287f90f2217dc29f8109106620ac6458291101d04a63ba8791024227f443440ad874e0522048c13d013644f402c400983ba0022007c4c9010a06c42104009801e320c004400f801e00243a68004801f02b41fd800502c200243d48091055e30840a7800f0a8a3374044841524ba0292048c0ad0f520d343b080ad07f617640b085eb0b8e00140a680910c4e151433d84d70ece03ac498892f0fe61fc44d782c3217a08dc3038609097e04ac09487ad0e86086c0e840ad82c2001400480ad077239fc6108cdd24ba3e6a056c005012200240a6816101de05ec3ec833916162c545828b010cf6151417183db186e02b438e8b0e82f70014048814d02c20ce45868b0b162a2c1452a8b0081df0a242c340918012234c048400f801e002206bc3ab00061c14077404d8aa2154c376865d0ebe035c026414d8012234c0a641738d161e3a0b0c0050012234c1dc8cbb18c9053e0df8008829b08a43f08cdd055635620a4c4c90845011e7fc86c70d96141c02386f8812b0b8c37e8beb1c1640ac2a38094820f150c6268f53020d04dea0988b68267102c07fc843022103c6144800481bb15147af40a7980a1e8a04cd1110f81006e0908845145900263f2801b013216f400482af026605046b88587007a22e49588ccd014e19a204cc01b01ba0eac00482af01e2135c09983fb013232542ec86270a8a14e4382833124be17ac22787d90139026600d834d01ba0eac37e8009055e04cc1fd8d710bb2189c04c854501e2050407389950ae602cc45c92b1016e179401e8ccd1c4903c600480991172134a06ec01b013214e410786c281af19e407840cf85da0bda05fc765215e2284250409980120abc00d841b1ae202642ec813307f6189c2a28539011223441d6833104d1026608e801b083635c404480bf00360d341d586fd1ae2176400482af02660fec31385450a7223441d685c701321d9c26b80e7079a14144dd84070d9502fe00d841b1ae2176400482af02660fec31385450a72022446883ad007a1e648e787a9017e1d9c26b93991326497c23889bd089e) (ReplayFast.packedGroup 6 0x113c062805105da0d1c07f80b1020e07b42a1857519b221e2085c6990335041e00280c500a20bb41a380b1037a07ba07fc0c51fd21eac01e85f70a7e12d4227803508e2025c42f8a01197a1ca45c39353070d025e002805105da0d1c07881bd012d00ce078938d000a1eac01e948501e2057402882ed021603fc0fb8033045e473c1358191070630bc50a8a0f02463b5c626817f02e2118410c810682170014078815d01fe082442f8a0118fa296c6f488c281ff0014078815d04c503ee6eb877b046503b662b8c7d01d9018600282d507460fa4463841e80a3018402880b681eb161c0c5862880a30184a01800502aa0184028940281bb08240794051800a01840e88051055e0a6452d816301f6082413c8a15141e3b5c68d896f01ea1d24019812301ba086430480ff13e2076c9f28571210210ba07fc051055e0184091820913960c747da40f580c2014415781d114b621347f48335002e0b8c59640b196b61dec5ac4061816200141a080510c8e001401c93bd00a20abc09680611e2618c42c388c705aa296c09c80f3142a1de43bd8ed702b629240eb87f9016608c47a3869c81e70a5442f4061800a0d04028829f00a2231c1488fe90072056c09693bd0ef6296c00282d5005623d4079838303ce21244218d4100c235bca5f40f3800a00ac73288f481df192c34d84c50c3d02c60788f9a80af00143cc8487174e175c07f868d07a20aec205405180ae01440589403016e03163c98115018902c602b938d00a20014a0181d1016e00cc0b1815502463dcc0b28a2080af0014143805700a202c401c9405025a00141508a5b004236ec0098383257a13ec3f489fd10f2026c375825a8163001402882a100ae0a24a02812d0556028c155812d1e2618eca028139142a283c68d8c4d026e0cec08840a3800a025416a82a10f2601c452d80a3257a102c0e186b9033e210c24081e308ba20543b984af04e209043a089c30631028e00280cd0a76119c41787e917fa194409a4057800a0a1c02880c900ad01ce3fd8531105d015e0028039025a014415093bd280a02542b182d50f26215c243805714b603bc78980a3108e328c5618ccb136e4abc3f480730162295c0c48bcf021633f2058c675048e0912051c0051e26121c09682a1277a02542b182d50f26215c05180f50162065407981890cc22f3c67e87e90217042c1c1845b185e136c50b84b7105103d600282d500ee216c94392512612432c12080a88147158c52b8675090e1e4c52d80a301621abc5fa824701661fa4153906c816327f44ed40a394b6158c03b87fb0a6a1aac330882f17ea08c405980b0812b29340024051800a028ca0180b7093a4e3404a817701ea0cd45968b4b16921dec37e82e300a105de00280b7068a500a04ac00503a202dca0180950bc205dc3cf820b07f244ec837830b0632302c3e38383047a06d4102837682ef0cd404a9403016e07440bb81dd16962d246f689ff189a2a1a0eec0b7280606f600280350f561e9a0bbc0050bc20d1c1b2844b01a649f44218ca309ea10ec2d893030cea296c60640958b2207440de81770129074619a822882ef001405b80f528050256104884d066a0cec5968a4716962d245a3877b1bda18ec6968a0113fe05dc3428c4d12ae02520dec005016e0574a0141ab82ba0012051c0a301e204b619d821e81470014051828681b71a6c0d540a3800a028c06d8341025a03c4a02815b277a1dec6dd80750f8e18a40de407585aa237429f80130f5617a40d894cf0e3e1bbc03a8806825b00141a082d50146036c46e80f1280a36f429f87ab025a068c31480aa8363001495e944b27da4dcc15c8c5a834719242ac80050bd236ec13e87950032070a0b3c00517262e343bd8166825b28044ff8c7d189a21e41c1812c814700140518286825b20cc709841e8147001406d8341014604b4a0281471e26055e31888dd002636ec52d87e9048e424c33a83cb10ce4f2a0a3c00505aa23742ab85d5045a051c0f8806126e652fc035801903621b4c0e1412d800a17840dc836b02ae04b40cc83fd257a14f421c911c8147036c0d188dd014504b6002812d02ad06f642f8a01140e27fc65e8c7d17ca313462288771c5a18dc5978b5903ba2d6a06dc00501b60a1a00fc0050ab2034c180820d03a20014151801f076e06f206dc00501b617141a082890552291201cc0390009036e0028287000a0a0406d834105120aa605594051402281c4ff8be5189a0aa4155c33b15e50aa619d8a5118fa43c457b8a3715ea28c4308428d8f3a3c7a140c00501b60a04143c2891f350a0600280ef0b7a001416a8591174a0a243d5940501fe102c29d84670f2a21c441790e50b161fa43128037070635e207fc0ff0009036e59f800505022ce41468341050e2c0406d885e851b0a0459c83ff166e1dec6f68a01197a31f414642818502128a064c129019105ee46e817a854700142c685890e76119416b42a1800a1e1c3878458852718dc149429f800a01c40eb428d94b61cc409c887902b22cdc37f9347051909e63188278840b19d491c416b82d600120e3c005116207f45384079800a1c3c837407580f201d42ff4115800a14fc2fb8155007a521425a84f904090316002853f0f2217dc01e8035239e1af424081c7018a04520e3c9fd259a0212047c0050f221c3c8378d3d00ba)))) (q (q (q (ReplayFast.packedGroup 6 0x38cc49887970b363352055c00b004601441a6820721da1102038c00b0ece17641a68761075601c42f5877d04460cdc1d681dd0836022465884171446256471992190b3a3352038c02300a2002c26b87670bb20ffc1a68761075608ec099841b04820224658932f082e288c510854f12b231f4a2490ed21e211042ad85c912b6089490c80e502b9014600585c6804708ac005c157048a008c0288107001604440b8812301b22062011c24500e2008c1224081836e020204ac711051901be2ac809480db03540d28ced03f9008e061806f00464a34028806100464a3416a8051020e033403680b10ef2296c07681ed015623747808d410fd20f2c26485270a4203cc00580292126071c0c240f382d2008a076c023251a0144083800b022202ac46e82651a82132411c9251024502ae01180cd00da02c400580fb0b0e04e463f80aa819b008c0ff877b043901b6036806f83ee008a036c023251a1de40058051022207d410a81f9047a03340bf853b00de01b443880610b8a02ac4ff8c4d01da08dc10840ed80464a34028811102fe07d410a80cd00da018400581f90a761de411e806f10e2171405589ff189a05c408381d101c235fc0a18cfd014e31e40b340dd9a7a062a011c023048a030e028800b02ee3e6a053c651098e186a043c0a90f3e021c11a8ced01aa066a04ac0dd0b19008e00580230259024608381110f26078404a871502e204fc40c4025804a01b2011c00b01da008c1578091013e296c07983e32571024600580b700a2008c076800b1f36041c0888025040238a2039c3e7012101ae2ac8111020e07e411e8037098e030a015d1730f7d008e122807302ae002c076809f14b600ac42f8a0118fa04e40ac8cbd0e62014408383ff06a61e4c14180950046190c0ed827303a2036409e813f03ae27f438a8e21092a1dbc244806b045d01ce076817b01da01c452d83ff001601441a980a70b8a217c0158a01196632f463e87310272056403980ed00e2002c01f8051020e044408584c907ca1e4494386bd0a6a121415f84af0b0204da085c05101da01c40b2822f182a043409e8791250e22149ac8481027d029e07680a7039e217a039c635021609ec0d381da80e30144083800b02221e4c0fc82d500e201cc0cf84c911ba06041bd40a7814e1712076c0ed02af002c7cd410b962a095458540ed8016075407680b700a2002c08881070416036409140ed848a0754005805107fe0a0c08586291fd2296c028835310be00ac5008cbd18fa278462281390c8a190c076402390be280463e8631004621da085ca5b00a20754141800b021618c443b8a151966217c2c385cf02ae2bf2085cfe914b6075400593bd02b6042c43b8a151d8e38cc659872910be113c2de81d90b0d042e2af80510506041c00581110c4a18ec15588dd27da1a64085809b253a06dc30e808501b213140f840ed83b607ec13b8b87171a4d4c8f840238a8a18c4028835310be0efc4a88a0104fe008c27280ec83ab0754122c00b2571075652d800b00a2044410a81f902e2079c7f493bd11ea1cac2de8bd7047e285c73841819afe33f2065c0cb0b55037632886550336037402e40f182221564425400b80a203c4088800b0066500a002c1d5000902fe05f8004818f031c0c040cf819e00120c1c183000900960128004810f021c002409d813a00120b7c16f000900de01b8004827704ec0024045808a0012120c26f00090036006800480a7014c002423f861a001211ec6f1000908ce356800482a7031c0a94231861600120c9c1930009085610a8004845f0b3c002422d86820012114c29d0009087e1a38004821f043c0024219864a0012106c365000906960d28004841731d4002420985e20012037c06f00090816651800484031ae400241fd94da001204fc09f000901c6038800483f3102c00241f5904e00120f8c69d000907be237800483c707d400241dda62600120edc0c70741075ea46800483a3128400241c3a66600120dad41b0009066e9e08004832b4c24002418fa62a00120c5d1f30009062639a800482ff3e7400241779e3a00120b8ccff0009035606a800481a7034c0024165977600120b1c31100090576063835082ab031c0fc4137862e001209ac3190009048e189800482330c54002411185da0012083c3a3000903fe1da800481bb083400240a98416001203ec1fd0009002e078940300160a6403e407f800a15bc42088c505da034ca0d92d524d6129ca5b8c49114e326203ec0f103a20014078805100160abc44882ed14b603fc08885a9020e09e427881bb01ba283c3bc9403024625bc1d8803d0c12521408f857d07e247cc042807d250a02a411f807e820f03c4083411181fe006c00540ff801603c415780ff020f500c00280f102b903fe52d81f701b900ce002820b07f20a5a005c005006603c400540ef800a19242ac941a812f1404396403381e200cca014059800a034c2ac85f128c6162c32a865108ba01749e08201027e2282019c0ef0066016404b80c501e207da04bc00500a20bb41a380c501e203f404b885f140232f4622890d04c5016602c80ef81e2074202cc00500a20bb4019834701e200f43d580c50bee14fca388035290a12d402e843b00b2354408580f71f0203bc02d818f03fa046418880b307064e340028a5b0f5600f42fb853f096a) (ReplayFast.packedGroup 6 0xc38280410093002c011811107f618ec6f49093142e0f2c4859204806f002c01580070ec20eac3b38001000600dc020c24b0bb100de005805100461c141fd863b1bd2424c50b8a0f121631343e08a3104be0d64399873d1fb100ae0058007050a00ac1d640359c66046c145402b8016001c116817c800f002c0118761069a01c420d802b0d16001c1fd8631006d001e005802300a201c420d876100561a2c2a5806306a6001c29c83ab069a1bf42b48001000600dc6538c370c6e18d45118a211d8e31f44f0919b00821f043df8049127625140e684bf12ee072c22b877d02aa1cba015c00b004601c420d806306a6001c29c83ab069a1bf43b0805907f6000400180350bd61df4a2382210292017c01b81390d2a1a4c50a85c31c6600ac2ca8ad280bf008c02886450116156c4a28065039500d6005802307561d841a6800700e2016429c80630002000c02f841b07f6150c08886fd006a0eb4314888120ba00ac2e1829b07ae01d406d8c312126077c4588a210c4a12dc03e8c7d0c3e21e406c8383026d00ae005802307f6150c82e8001069a1bf44c08077011604e450a8a171dae242c0158dda8117008c02886430c8a11f203bc0230016000429c834d0dfa466c1cc8a17141e022c4858c4d04ea1efc653850b029901d6011829b07ae036c04c403580160eac003853900c601640008071069a1d8400187ab00be14fc08880f7006a00f42fb8131022a1b040d980770d36149421d8d65105e28a4901805b057a23e40ce807d08120e0c0b1405f8016106c1fd85430dfa105402f40598016008c0288569000e14e41d5834d0dfa1d8402c86c50002000c36081b32126077c51084d918fa466c0c640598046002c3b0800700c601c402c83ad0a720d342ec80890bde06a412780370016008c028841b07561bf431f8001000632a41e28a2118fa27848cd80970f7d01c600380b70016001c29c83ab069a1d8403a802300a2002c03880fd00c6044400383ab069a1bf43b0821f07f61b0405081bd121a10d2050c00b00460eac34c855f0002000c04ccc3101be2882038c00b000e14e41a68761075601c403ac5eb000638fa038c00b004617640318111000e1d84360800d07f618ec000800321250036006813a80cb1a5434985c280c7002c003802f8a721d9c012c00b00461d84000800323bd001e005834d0ec20eac003806311ba019401285eb0efa01c41fd802f08361a2c0018075075a3b247578c4280eb002c2f58107037210841e5920b1d9100be005800700e2018c03280250ec2002c011805107f615141d5834d0bd61df408383530dfa14fc13282670bba00fc00080031d9231cc4e882e5197a27845638f770f82113c22984ad005e120c4a180bd010901c6005800700c6019401285eb032605b2012c00b020e044446e876127da3db46a08003036e0eb41e584c9004a0fec038841b0d1602ec44e40718d4223746dd8239279620c40c44025820e07d401240658016001c3b0876700e201d42f5806508361a2c005805100460eac1a6877d07f6151431886fd0ec2000406b80030e960bac17489c5141e2b1c7bb829306d1019600580750bd6019403140758016001c03883fb00c60eac3b0809908361a2c03a409980160fec46e876100ea19d40098dbb279613ec0d84075801615141a686fd089203aa038c00b00c6064c1d6817d000e01c403a806280e3002c0318193075a051c0be40638046002c003834d0ec21764315867b006d014e1648d1b04a900de00580230ec2000c72f40078016008c02883ab069a1bf43b0803700a60fec0318001000601c42f5877d1d9227445f28cbd13c240ac5128da91eee1efc3e081eb08a6094c003822f130a0f2c285889c80e3041c08888dd05aa4fb47b68d41253a06dc0e384c901b61eac6dd8d550306186c32581f080c7002c02983fb006e0eac1a686fd0ec2135c03185eb0efa01c420d8543000631ca038c00b00cb0cdc1aa83ac80c7002c3b0876707b6135c02983fb07560d3437e823b0002000c031841b0e8a150c4f18a2301ce02648a787bf138a096412f825d0d26240449b898102aa45cc3974063806e1a6446e80132796192c0d84053801600dc0c983ad066e068c2f540378016008c3b085d900c600dc1fd863b081e041c005802302220eac0008003027230c450b83cb121601941bc4037801617641ff834d0ec20eac01b85eb0efa3b247198a2300160144011834d142a51244f183ab0dfa0004001813903ca190406340378016018c2ac8569020e04441d5834d0dfa1d8410a817103f2048c0f38651047e00dc000800301c2014c0538cfd0cea0f2c264889703be13fc05040638016008c02885d907560d3437e87610ece135c03883fb00c617ac3be82230162288c51088111c6624c463e8daf0eb2151c05587f5030d018e005802300a217641fd863b069a00e41d6858700c6030c5118a21144e3b5c63e89c1040e37a4a2490ed00921c8c4c78579020a05d2061c00b004618ec1ed834d14a228c444a87f70e9e160c2d2898f0156285450c8ed712b2270490c8101020615e422a81748157002c011834d289202aa031c00b0046014431d834d0dfa018c0a480b1144628845138e33126231f44e080ab03421cdc85585a48163008c0058051069a1bf40a4806307b6294451888970b4a160c4be80ab142a)) (q (ReplayFast.packedGroup 6 0xeb41ff801f083617bc029800b000e0eb4001801100d605f200fc0510046002c00881070bb21d84003834d000600043d4801f0cf63cc45fe92d7142a283c50d87f10fe628844b78f53112e16ac1e5828f12621c0401285eb03d6086c4818253045d009602b8002803f215c2ab80f102de30fc38a80be8023002c00383ad0022007619985388023004400cc17b0005004600580110bd6001c0b64011800e02dc0058023000617640518760800f0044003811c8023002c01180030f26083400880ef043e06d400087a905b2081431281c5018100460d580078016034c1a680030326070c00388530ff20a7c0df87a90bd6078c00f801d0ef21dbc6d382bf0231001e0058023000e070c3b3876107b6064c006801101120ddc1c182288023034c00181e30b5d00360058026800f002c011819300061d840e180a30bb1000e00583ab00060abc0008007001a004420d8025003200ac1d68629005e1d9c2b780cf107e0372017c02300a2002c1fd86310a9614e4382838b10f221fc50a8a17141e286c05c80b51dae346c498890b069e038c34482e90fde11443d68259097e1f0a015c00b000e14e4361800b004600641fd802500220eac382800100661e7c05482d9046204d43a2838322910096001800d000e047414c80b68033001c05b800b0046000c15780110836152c00680070a720eac382800100fe039c0a08767141e08341c5887d0c4a06d2008c00b0046000c00688c5000e14e41d5870500020abc2698767071600441fd88790a8a039c5074011800600344628144801b002c01180070a72000c00082af0756176431580190e36003420d80890a964b5c4d089bd0022012c1fd81bb082a2f6c811867f142a46548bd84bf1dae13742cc4011801602242ec83ad0bde385a006c007023a002c0118003055e000400385390bb2003400881110376285476b83fb003218ac01980a901ea43a4524844f016602743ed819a8033008c005805100060abc2ec862b07561c14000834d10ee285450b8a191dae242c4e08697004a0fec2a280190836105445a902311d240a200cc00b00460144017800300020eac1a685d9000e00941fd82af0a8a18ac43b8a1712161a5c50a8e331d8e283c29c8591005619f400c85eb0efa36a4a8480cb1eed00be005802300a2000c00083ab069a1764003802507f60abc2a2862b10ee28644e08a151dae14e438283ad01ea06a402188e903590066005800300020eac2ec8007004a0fec3d582af0a72164401586750022134c42a85e5007a05e400c807d1cda09440f7881717be4362015c02300a21c1400b82e705ca15143158877142e242c34b8a191382283c4b78a151c662f6c16184bf0dda25ec16084790fde089c3ad402580460144005800300020abc1d585d90c56001c43b8a1712161a5c50c89c1141e25bc50a8e33069a14e4382800d0836022401680c106ba12e425f82e505ce0eb437681ab058217ac3be931c801b001c08e800b000e000c15780010a7217640088111001a02da008c00b004601441d5862b10ee285c4858697141e25bc4ae87050ece135c073838b079a4be41af812704b2097c12e804c800f002c008822d0bd6001c001826d02d9001e00580110e360ffc0018001055e001c00f80250056044410c810704160fa411780d90a3a04da015c00b0046014420a83fb0836152c04485d90c560eac382876709ae039c5379399006224c43c7932f141e26ec23b84dd135e03a4149887d0d920b0c1c940258016004411685eb0016012c0b6401f835e3c6a008c00b00060044136864704050046011800b00060abc2ec862b000e022420d854b069a0eac38280110bd61df400e821904160eb42f7811f11e6199467c401d8046002c15785d90c56106c2a5800109ae24c483289af03e607ac67c801d0059004600580070112000c157841b0a960eac3828061048200e40524007837e000e00580230006007c01283fb0c6209243b040038046002c00f87610022106c34583ab0e0a001c11685eb004a0fec31885450056044438d822300061f6c3ee818f075a18a462189a1134a315c4c8821320562f942b882c3015a198a001c02300161d8400f800100062ff42ec80070a7e1e74008841b0d162374116802507f618c426a808d04860b3404285270a4a4fac25583ad0c52113c6218bd521d1004600580230ec2007c000800317fa176400380110057002c0118051003e00941fd85450ece1d841d5800100061c1426b80e701d624c4507869113c60a4c07c40258046002c017801f000e1d840008bfd0782176200fc00b0ec20eac015841b003e00941fd8543006a0004001800b00460144382853907f604441a987610d8206cc8498fe51442190c32282e518fa278443c87c107060e641298441022e064201ac00b0056009400f80070ec20eac017800100161c1408380490bb2002c08383fb0222106c3ce824d075a01cc31480e50102013c676816b0cea0254097805a804b007c003879d08d601b4037401f80161d9c00f80250a7100be00580030ec1007e005802b0836007c1fd854302bd007e0058007045a17ac0058337003e0eb2015c02300161d841d5802b0002000c382802f07f61b0484980a104c100be0058761000e00ac0178003010e17ac0d98035144500be005802f0057002c01580070ec20eac01b81070002) (ReplayFast.packedGroup 5 0x14e4008800707f61d84360800d0836459c4d58a2101ca2432006c023001600243608761001e14e400383fb002218c4001800d242a07a48494013801e001c001809f0212002c0118007001200441fd87610d82004c20d8a5b0051004e0038003013e04a4007c023001601440048539000e0fec008863100061d242ec80010f5221dc7068a15141e1d8468d896f001e004c20d8089018200b40cb815121ad004e011800b0022002429c80010bb238343b08003003602da007c00b000e000400984148013002c001801700120f8c3b04009801601440118011004a106c3458027002e001c1fd86310a8a0d3400187a900120eb40528c4301ca29bc08389a102e6008462b8991205600fc52480150c1203440a589250b4d0026011800b0f52005c29f80030f220044012841b0d16009c46e800707f618c468085f7001210e40958d6b09ae21b4083800e804f002c00b88dd000e0fec0088545000616f404f81b923a21e449f58109001219d43b087a91ad635cc0b081990fd2108408380ea802f008c005800d000e0fec0088003004e2ccc3d484d7002d009e0058023004a001c20a80890bb2106c00683ff07f600443188545069a1d84014806725ae044c1f08c43137a2884023402580060324011800b0bb2003400383fb002218c42a2834d037e1ea43b0925b002e19ec5fe8a0f05ce0b9462587f30fe2313425f8f530f59004e00580230022001c1fd80030bb204944228a2d20da083c3b040118026004405b40138026004400180c50239007e3d4876709ae390c2f640138046002c2ec8007055e004429c83fb0c7604e45078c4d1432270400e8013016d0076011800b07f6176431d8761083602240a784150805004e09080028023002c00e83ad02fa00440018021002636ec07f89fd1ad6026a00ec0110a7e4fac680843901b5006606480028023002c0118051000e0fec2ec863b055e0ffc3b0834d00220eb42c38019083602246218d1b02a50066005834d00220eb40be802300160abc3b0800707f6176431d80030272283c6268f53069a00442c38a1913823fe40e489d9090e157c42b87910e9208ec04887830ece01a47b58bb903ce19d43f48a570eda30140ca40118016014401180030f22001c1fd85d90c760abc1ff876101fa00e402280110836022420a854302a600ec68d8dcd0b3e02cc2388019020e075c09a877303a645b200cc00b0046150c31d876709ae32c402a8a20802317942af84870105001e001807b000e02dc001817b0016001c00180111666135c3d482af037e002c1d6841b011217bc2ef4011800e02dc00c800b000e0eb400e800b004601442ec8761000e))) (q (q (ReplayFast.packedGroup 3 0xa008c009000e000c087809e801f0064006c0230016000c004870f0e36001c1fd85d90c76003415788530ff22ccc2a28a2d0ec6135c20d8089082a11c44cc82691e9d003600580510046001c1fd85d90c760ffc00180090f0e1c3c3b0800d0836022420a854319e2054c69a89a1137a3b5c1528d61234a02bc283400d8016008c00383fb0bb218ec001800905421e1c104800d001e00446f48a151dae43a42278233189d00460058000801f0024001878700f2001c049809f0fb6063a006c00300120a843c38209042d0026011800b000e0fec00180110a8a002429c800f001a1f4c00f400d8016008c02880130012) (ReplayFast.packedGroup 2 0x1c006853900020fec2ec863b10ee283c6268a19138200743b0870f20da1fa40d9400d800600243c3870f001a237400788530d5214fc0e086ba801f008c0058761001e106c009868b000e0fec31880110a86002438d8003021e0eb462189a118ae264424982132056376c16182570c0d004e0068009011e)) (q (ReplayFast.packedGroup 1 0x8c0058009000e0fec00185d90c76000443b8a151a36003c42987f90ec611c4008841b0112105486b40118006003c6758008801f008c00580030012) (ReplayFast.packedGroup 0 0x160024001878700f2000400685390e1e34f4002805c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458539 : (runProg 6 (evenMask 217) (s2458539,get4 s2458539 0) p2458539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h53 h58 h59 h61 h64 h91 h100 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458539 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2841 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z876,Z3859,Z876,Z876⟩,(R u28 Z1588 28),Z2283⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3198,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1079,Z3951,Z1079,Z1079⟩,(R u100 Z1775 100),Z2388⟩,⟨⟨(R u28 Z530 28),Z3375,(R u28 Z530 28),(R u28 Z530 28)⟩,⟨Z1275,Z4034,Z1275,Z1275⟩,(R u7 Z1962 7),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z703 7),Z3663,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1480 u125 125),Z4144,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2158,Z2662⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2901 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,Z3882,Z905,Z905⟩,(R Z1636 u92 92),(R Z2327 u125 125)⟩,⟨⟨(R u65 Z399 65),Z3244,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1126 7),Z3973,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1837 100),Z2413⟩,⟨⟨Z583,Z3441,Z583,Z583⟩,⟨(R u28 (R u27 Z1328 27) 28),Z4055,(R u28 (R u27 Z1328 27) 28),(R u28 (R u27 Z1328 27) 28)⟩,(R u71 Z2000 71),Z2551⟩,⟨⟨Z746,Z3718,Z746,Z746⟩,Z1502,(R Z2193 u59 59),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u121 Z2937 121),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z980,Z3908,Z980,Z980⟩,(R u65 Z1676 65),Z2345⟩,⟨⟨Z443,Z3296,Z443,Z443⟩,⟨Z1174,Z3993,Z1174,Z1174⟩,(R Z1874 u5 5),Z2433⟩,⟨⟨(R Z627 u69 69),Z3519,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u28 Z1388 28),Z4091,(R u28 Z1388 28),(R u28 Z1388 28)⟩,Z2064,(R Z2589 u122 122)⟩,⟨⟨Z790,Z3762,Z790,Z790⟩,Z1526,Z2226,(R (R u53 Z2722 53) u61 61)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3083,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1025 u5 5),Z3928,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1724,Z2369⟩,⟨⟨(R u27 Z480 27),Z3317,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u57 Z1226 57),Z4013,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1921 6),Z2469⟩,⟨⟨(R u70 Z668 70),Z3593,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1451 u61 61),Z4122,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u121 Z2104 121),Z2629⟩,⟨⟨(R u65 Z835 65),Z3803,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1552 27),Z2256,(R u120 Z2794 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2886 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z3863,Z884,Z884⟩,(R Z1611 u64 64),(R Z2299 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1091 70),Z3957,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1784,Z2393⟩,⟨⟨Z557,Z3382,Z557,Z557⟩,⟨Z1300,Z4039,Z1300,Z1300⟩,(R u7 Z1971 7),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z717 71),Z3690,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1484,Z4150,Z1484,Z1484⟩,(R Z2166 u122 122),Z2675⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2905 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,Z3886,Z921,Z921⟩,Z1640,Z2331⟩,⟨⟨(R u65 Z408 65),Z3256,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1142 71),Z3977,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1842 100),Z2418⟩,⟨⟨Z596,Z3467,Z596,Z596⟩,⟨(R u28 (R u27 Z1376 27) 28),Z4061,(R u28 (R u27 Z1376 27) 28),(R u28 (R u27 Z1376 27) 28)⟩,Z2005,(R Z2562 u58 58)⟩,⟨⟨Z758,Z3727,Z758,Z758⟩,Z1511,Z2201,(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u121 Z2944 121),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z999 u92 92),Z3914,(R Z999 u92 92),(R Z999 u92 92)⟩,(R u65 Z1684 65),Z2356⟩,⟨⟨Z453,Z3300,Z453,Z453⟩,⟨Z1194,Z3997,Z1194,Z1194⟩,Z1889,Z2457⟩,⟨⟨(R u6 Z635 6),Z3534,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u28 Z1392 28),Z4095,(R u28 Z1392 28),(R u28 Z1392 28)⟩,(R u57 Z2074 57),Z2594⟩,⟨⟨(R u1 Z802 1),Z3778,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1533,Z2233,(R u53 Z2758 53)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3100 u92 92) u122 122),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1041,Z3936,Z1041,Z1041⟩,(R u100 Z1731 100),Z2376⟩,⟨⟨(R u27 Z493 27),Z3321,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u57 Z1234 57),Z4018,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1935 70),Z2476⟩,⟨⟨(R u70 Z676 70),Z3602,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1455,Z4126,Z1455,Z1455⟩,Z2117,Z2639⟩,⟨⟨Z847,Z3810,Z847,Z847⟩,Z1564,(R u100 Z2260 100),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2890 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,Z3874,Z894,Z894⟩,Z1622,Z2303⟩,⟨⟨(R u1 Z373 1),Z3211,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1099 70),Z3961,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1826 100),Z2398⟩,⟨⟨Z566,Z3390,Z566,Z566⟩,⟨(R (R Z1317 u92 92) u122 122),Z4045,(R (R Z1317 u92 92) u122 122),(R (R Z1317 u92 92) u122 122)⟩,(R u7 Z1977 7),(R u121 Z2522 121)⟩,⟨⟨(R u71 Z726 71),Z3697,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1488,Z4156,Z1488,Z1488⟩,Z2170,(R u120 (R u100 Z2679 100) 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2909 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z937,Z3900,Z937,Z937⟩,(R u1 Z1653 1),Z2335⟩,⟨⟨Z417,(R Z3260 u125 125),Z417,Z417⟩,⟨(R u71 Z1150 71),Z3981,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1849 100),Z2422⟩,⟨⟨Z610,Z3483,Z610,Z610⟩,⟨(R u28 (R u27 Z1380 27) 28),Z4080,(R u28 (R u27 Z1380 27) 28),(R u28 (R u27 Z1380 27) 28)⟩,(R u120 Z2040 120),(R Z2567 u58 58)⟩,⟨⟨Z775,Z3739,Z775,Z775⟩,Z1516,Z2217,(R u53 Z2703 53)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u121 Z3028 121),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1003 u92 92),Z3920,(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1698,Z2360⟩,⟨⟨Z460,(R u120 Z3304 120),Z460,Z460⟩,⟨(R u120 Z1202 120),Z4001,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R (R Z1904 u69 69) u117 117),(R Z2461 u64 64)⟩,⟨⟨(R u6 Z644 6),Z3563,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u28 Z1401 28),Z4101,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R u57 Z2081 57),Z2606⟩,⟨⟨Z814,Z3786,Z814,Z814⟩,Z1537,Z2242,(R u53 Z2762 53)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R Z3104 u92 92) u122 122),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1056 u69 69) u117 117),Z3941,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,Z1746,Z2380⟩,⟨⟨Z507,Z3331,Z507,Z507⟩,⟨(R u121 Z1252 121),Z4023,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1944 70),Z2483⟩,⟨⟨Z686,Z3632,Z686,Z686⟩,⟨Z1462,Z4132,Z1462,Z1462⟩,(R Z2138 u58 58),Z2643⟩,⟨⟨Z856,Z3833,Z856,Z856⟩,Z1576,(R u100 Z2264 100),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2895 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z3878,Z898,Z898⟩,Z1629,Z2315⟩,⟨⟨(R u1 Z382 1),(R (R Z3235 u61 61) u64 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1105,Z3965,Z1105,Z1105⟩,(R u100 Z1830 100),Z2409⟩,⟨⟨(R Z577 u92 92),Z3417,(R Z577 u92 92),(R Z577 u92 92)⟩,⟨(R (R Z1321 u92 92) u122 122),Z4050,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,(R u71 Z1993 71),(R Z2537 u117 117)⟩,⟨⟨(R u71 Z732 71),Z3710,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1496,Z4167,Z1496,Z1496⟩,Z2179,(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2927 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z950 u91 91),Z3904,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u1 Z1659 1),Z2340⟩,⟨⟨Z434,(R u120 Z3292 120),Z434,Z434⟩,⟨(R u71 Z1156 71),Z3987,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u53 Z1860 53),Z2429⟩,⟨⟨Z618,Z3491,Z618,Z618⟩,⟨(R u28 (R u27 Z1384 27) 28),Z4084,(R u28 (R u27 Z1384 27) 28),(R u28 (R u27 Z1384 27) 28)⟩,(R u100 Z2048 100),Z2577⟩,⟨⟨Z784,Z3757,Z784,Z784⟩,Z1520,Z2221,(R u53 Z2710 53)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3050 u91 91),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u53 Z1013 53),Z3924,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R Z1716 u36 36),Z2365⟩,⟨⟨Z469,(R u120 Z3308 120),Z469,Z469⟩,⟨Z1216,Z4009,Z1216,Z1216⟩,(R u6 Z1914 6),Z2465⟩,⟨⟨(R u6 Z653 6),Z3575,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1439,Z4116,Z1439,Z1439⟩,(R u121 Z2096 121),(R Z2618 u59 59)⟩,⟨⟨(R u65 Z828 65),Z3793,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1544,Z2252,(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1067 6),Z3945,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1768 u36 36),Z2384⟩,⟨⟨(R Z525 u91 91),Z3339,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1269,Z4029,Z1269,Z1269⟩,(R u70 Z1950 70),Z2487⟩,⟨⟨(R u7 Z695 7),Z3642,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1476 u125 125),Z4138,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R Z2143 u58 58),Z2647⟩,⟨⟨Z866,Z3840,Z866,Z866⟩,Z1584,Z2268,(R u120 Z2837 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2849,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z878,Z3860,Z878,Z878⟩,Z1590,Z2285⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3200,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1084,Z3952,Z1084,Z1084⟩,(R u100 Z1777 100),Z2389⟩,⟨⟨(R u28 Z533 28),Z3376,(R u28 Z533 28),(R u28 Z533 28)⟩,⟨(R u28 Z1280 28),Z4035,(R u28 Z1280 28),(R u28 Z1280 28)⟩,(R u7 Z1965 7),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z706 7),Z3665,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1481,Z4145,Z1481,Z1481⟩,Z2161,(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2902 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z907 27),Z3883,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1637,(R Z2328 u125 125)⟩,⟨⟨(R u65 Z402 65),Z3245,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1127 7),Z3974,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1838 100),Z2414⟩,⟨⟨Z584,Z3443,Z584,Z584⟩,⟨(R u27 Z1333 27),Z4056,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u71 Z2002 71),Z2553⟩,⟨⟨Z749,Z3719,Z749,Z749⟩,Z1508,(R Z2194 u59 59),Z2688⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u121 Z2938 121),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z981,Z3911,Z981,Z981⟩,(R u65 Z1679 65),Z2346⟩,⟨⟨Z448,Z3297,Z448,Z448⟩,⟨(R Z1186 u56 56),Z3994,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1879,Z2434⟩,⟨⟨(R Z628 u69 69),Z3521,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u28 Z1389 28),Z4092,(R u28 Z1389 28),(R u28 Z1389 28)⟩,(R u57 Z2067 57),(R Z2591 u122 122)⟩,⟨⟨Z791,Z3763,Z791,Z791⟩,Z1528,Z2227,(R (R u53 Z2725 53) u61 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3084,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1031,Z3933,Z1031,Z1031⟩,Z1725,Z2371⟩,⟨⟨Z481,Z3318,Z481,Z481⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4014,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u6 Z1923 6),Z2471⟩,⟨⟨(R u70 Z670 70),Z3594,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1452 u61 61),Z4123,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u121 Z2106 121),Z2632⟩,⟨⟨(R u65 Z837 65),Z3805,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u27 Z1553 27),(R u100 Z2257 100),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2887 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z886,Z3866,Z886,Z886⟩,Z1616,(R Z2300 u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1093 70),Z3958,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1786,Z2394⟩,⟨⟨Z560,Z3384,Z560,Z560⟩,⟨Z1301,Z4040,Z1301,Z1301⟩,(R u7 Z1973 7),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u71 Z720 71),Z3691,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1485,Z4151,Z1485,Z1485⟩,(R Z2167 u122 122),(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2906 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z3896,Z925,Z925⟩,(R u1 Z1644 1),Z2332⟩,⟨⟨(R u65 Z409 65),Z3257,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1144 71),Z3978,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1846 100),Z2419⟩,⟨⟨Z599,Z3469,Z599,Z599⟩,⟨(R u28 (R u27 Z1377 27) 28),Z4062,(R u28 (R u27 Z1377 27) 28),(R u28 (R u27 Z1377 27) 28)⟩,Z2011,(R Z2563 u58 58)⟩,⟨⟨Z760,Z3733,Z760,Z760⟩,Z1512,Z2206,(R u120 (R u100 Z2692 100) 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1000,Z3917,Z1000,Z1000⟩,(R u65 Z1685 65),Z2357⟩,⟨⟨Z454,(R u120 Z3301 120),Z454,Z454⟩,⟨(R u120 Z1196 120),Z3998,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R (R Z1901 u69 69) u117 117),(R Z2458 u64 64)⟩,⟨⟨(R u6 Z638 6),Z3545,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u28 Z1393 28),Z4096,(R u28 Z1393 28),(R u28 Z1393 28)⟩,(R u57 Z2076 57),Z2597⟩,⟨⟨(R u1 Z804 1),Z3780,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1534,Z2235,(R u53 Z2759 53)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R Z3101 u92 92) u122 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R Z1053 u69 69) u117 117),Z3937,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u100 Z1733 100),Z2377⟩,⟨⟨Z496,Z3323,Z496,Z496⟩,⟨(R u57 Z1235 57),Z4019,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1938 70),Z2477⟩,⟨⟨(R u70 Z677 70),Z3613,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1456,Z4129,Z1456,Z1456⟩,Z2119,Z2640⟩,⟨⟨Z849,Z3817,Z849,Z849⟩,Z1569,Z2261,(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2892 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z895,Z3875,Z895,Z895⟩,Z1623,Z2304⟩,⟨⟨(R u1 Z376 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1100 70),Z3962,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1827 100),Z2399⟩,⟨⟨(R Z574 u92 92),Z3412,(R Z574 u92 92),(R Z574 u92 92)⟩,⟨(R (R Z1318 u92 92) u122 122),Z4046,(R (R Z1318 u92 92) u122 122),(R (R Z1318 u92 92) u122 122)⟩,(R u7 Z1978 7),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z727 71),Z3703,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1490,Z4157,Z1490,Z1490⟩,Z2172,(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2910 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z945 u91 91),Z3901,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u1 Z1655 1),Z2336⟩,⟨⟨Z421,(R Z3261 u125 125),Z421,Z421⟩,⟨(R u71 Z1152 71),Z3982,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1850 100),Z2424⟩,⟨⟨Z612,Z3486,Z612,Z612⟩,⟨(R u28 (R u27 Z1381 27) 28),Z4081,(R u28 (R u27 Z1381 27) 28),(R u28 (R u27 Z1381 27) 28)⟩,(R u100 Z2042 100),Z2570⟩,⟨⟨Z777,Z3746,Z777,Z777⟩,Z1517,Z2218,(R u53 Z2704 53)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z3036 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1004,Z3921,Z1004,Z1004⟩,Z1701,Z2361⟩,⟨⟨Z463,(R u120 Z3305 120),Z463,Z463⟩,⟨(R u120 Z1204 120),Z4002,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1905,Z2462⟩,⟨⟨(R u6 Z647 6),Z3564,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1428,Z4113,Z1428,Z1428⟩,(R u57 Z2083 57),Z2610⟩,⟨⟨(R u65 Z821 65),Z3787,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1538,(R Z2247 u36 36),Z2770⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3158,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z3942,Z1057,Z1057⟩,Z1757,Z2381⟩,⟨⟨Z513,Z3333,Z513,Z513⟩,⟨(R u121 Z1260 121),Z4024,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1946 70),Z2484⟩,⟨⟨(R u7 Z688 7),Z3633,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1466,Z4133,Z1466,Z1466⟩,(R Z2140 u58 58),Z2644⟩,⟨⟨Z858,Z3835,Z858,Z858⟩,(R Z1581 u91 91),Z2265,(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2896 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z900 27),Z3879,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1633,(R Z2323 u125 125)⟩,⟨⟨(R u1 Z385 1),(R (R Z3236 u59 59) u64 64),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1110,Z3966,Z1110,Z1110⟩,(R u100 Z1832 100),Z2410⟩,⟨⟨(R Z578 u92 92),Z3420,(R Z578 u92 92),(R Z578 u92 92)⟩,⟨(R u28 (R u27 Z1323 27) 28),Z4052,(R u28 (R u27 Z1323 27) 28),(R u28 (R u27 Z1323 27) 28)⟩,(R u71 Z1994 71),Z2541⟩,⟨⟨Z735,Z3712,Z735,Z735⟩,Z1497,Z2181,(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2928 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,Z3905,Z951,Z951⟩,(R u65 Z1670 65),Z2341⟩,⟨⟨Z437,Z3293,Z437,Z437⟩,⟨Z1158,Z3988,Z1158,Z1158⟩,(R u53 Z1864 53),Z2430⟩,⟨⟨Z619,Z3495,Z619,Z619⟩,⟨(R u28 (R u27 Z1385 27) 28),Z4087,(R u28 (R u27 Z1385 27) 28),(R u28 (R u27 Z1385 27) 28)⟩,(R u120 (R u100 Z2049 100) 120),Z2583⟩,⟨⟨Z786,Z3758,Z786,Z786⟩,Z1522,Z2222,(R u53 Z2712 53)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3052,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u53 Z1017 53),Z3925,(R u53 Z1017 53),(R u53 Z1017 53)⟩,(R u100 Z1720 100),Z2366⟩,⟨⟨Z472,Z3309,Z472,Z472⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4010,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u6 Z1915 6),Z2466⟩,⟨⟨(R u70 Z661 70),Z3586,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1440,Z4117,Z1440,Z1440⟩,(R u121 Z2098 121),(R Z2620 u59 59)⟩,⟨⟨(R u65 Z830 65),Z3794,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1547 27),Z2253,(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1074 6),Z3946,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1769 u36 36),Z2385⟩,⟨⟨(R Z526 u91 91),Z3341,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u28 Z1270 28),Z4030,(R u28 Z1270 28),(R u28 Z1270 28)⟩,(R u70 Z1951 70),Z2488⟩,⟨⟨(R u7 Z697 7),Z3644,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1477 u125 125),Z4139,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2150,Z2649⟩,⟨⟨Z868,Z3841,Z868,Z868⟩,(R Z1585 u91 91),(R u100 Z2269 100),(R u120 Z2838 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2850,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z880,Z3861,Z880,Z880⟩,(R u28 Z1593 28),Z2294⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3204,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1086 70),Z3953,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1778 100),Z2390⟩,⟨⟨(R u28 Z539 28),Z3378,(R u28 Z539 28),(R u28 Z539 28)⟩,⟨(R u28 Z1281 28),Z4037,(R u28 Z1281 28),(R u28 Z1281 28)⟩,(R u7 Z1967 7),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨Z709,Z3670,Z709,Z709⟩,⟨Z1482,Z4146,Z1482,Z1482⟩,(R Z2164 u122 122),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2903 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z913 27),Z3884,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1638 u92 92),Z2329⟩,⟨⟨(R u65 Z403 65),Z3247,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1130 7),Z3975,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1839 100),Z2415⟩,⟨⟨Z586,Z3445,Z586,Z586⟩,⟨(R u27 Z1334 27),Z4057,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u71 Z2003 71),Z2554⟩,⟨⟨Z752,Z3721,Z752,Z752⟩,Z1509,(R Z2195 u59 59),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u121 Z2942 121),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z989,Z3912,Z989,Z989⟩,(R u65 Z1681 65),Z2348⟩,⟨⟨Z450,(R u120 Z3298 120),Z450,Z450⟩,⟨Z1191,Z3995,Z1191,Z1191⟩,Z1880,Z2435⟩,⟨⟨(R Z630 u69 69),Z3524,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u28 Z1390 28),Z4093,(R u28 Z1390 28),(R u28 Z1390 28)⟩,(R u57 Z2070 57),(R Z2592 u122 122)⟩,⟨⟨Z792,Z3775,Z792,Z792⟩,Z1531,Z2229,(R (R u53 Z2726 53) u61 61)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3095,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1032,Z3934,Z1032,Z1032⟩,Z1727,Z2372⟩,⟨⟨(R u27 Z484 27),Z3319,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4015,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u6 Z1924 6),Z2472⟩,⟨⟨(R u70 Z673 70),Z3595,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1453 u61 61),Z4124,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u121 Z2107 121),Z2633⟩,⟨⟨Z840,Z3806,Z840,Z840⟩,Z1562,(R u100 Z2258 100),Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2888 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z889,Z3868,Z889,Z889⟩,Z1617,(R Z2301 u61 61)⟩,⟨⟨Z368,(R (R Z3209 u122 122) u125 125),Z368,Z368⟩,⟨(R u70 Z1095 70),Z3959,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1789,Z2395⟩,⟨⟨Z562,Z3385,Z562,Z562⟩,⟨Z1312,Z4041,Z1312,Z1312⟩,(R u7 Z1974 7),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u71 Z721 71),Z3692,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1486,Z4152,Z1486,Z1486⟩,(R Z2168 u122 122),Z2677⟩⟩,⟨⟨⟨Z88,(R u120 Z2907 120),Z88,Z88⟩,⟨Z928,Z3897,Z928,Z928⟩,(R u1 Z1647 1),Z2333⟩,⟨⟨(R u65 Z411 65),(R Z3258 u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1146 71),Z3979,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1847 100),Z2420⟩,⟨⟨(R Z601 u5 5),Z3472,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u28 (R u27 Z1378 27) 28),Z4077,(R u28 (R u27 Z1378 27) 28),(R u28 (R u27 Z1378 27) 28)⟩,(R (R Z2034 u36 36) u56 56),(R Z2565 u58 58)⟩,⟨⟨Z771,Z3735,Z771,Z771⟩,Z1513,Z2211,(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u121 Z3026 121),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1001 u92 92),Z3918,(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1687,Z2358⟩,⟨⟨Z457,Z3302,Z457,Z457⟩,⟨(R u120 Z1198 120),Z3999,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R (R Z1902 u69 69) u117 117),(R Z2459 u64 64)⟩,⟨⟨(R u6 Z641 6),Z3546,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u28 Z1394 28),Z4099,(R u28 Z1394 28),(R u28 Z1394 28)⟩,(R u57 Z2078 57),Z2600⟩,⟨⟨(R u1 Z809 1),Z3782,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u27 Z1535 27),Z2236,(R u53 Z2760 53)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z3102 u92 92) u122 122),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1054 u69 69) u117 117),Z3938,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,Z1736,Z2378⟩,⟨⟨Z501,Z3327,Z501,Z501⟩,⟨(R u121 Z1249 121),Z4021,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1940 70),Z2481⟩,⟨⟨(R u70 Z679 70),Z3619,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1457,Z4130,Z1457,Z1457⟩,Z2122,Z2641⟩,⟨⟨Z852,Z3823,Z852,Z852⟩,Z1570,Z2262,(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2893 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z3876,Z896,Z896⟩,Z1627,Z2306⟩,⟨⟨(R u1 Z377 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1102 70),Z3963,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1828 100),Z2401⟩,⟨⟨Z575,Z3413,Z575,Z575⟩,⟨(R (R Z1319 u92 92) u122 122),Z4047,(R (R Z1319 u92 92) u122 122),(R (R Z1319 u92 92) u122 122)⟩,(R u71 Z1988 71),(R u121 Z2528 121)⟩,⟨⟨(R u71 Z729 71),Z3707,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1491,Z4165,Z1491,Z1491⟩,Z2175,(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2911 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z948 u91 91),Z3902,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u1 Z1656 1),Z2337⟩,⟨⟨Z425,(R Z3263 u125 125),Z425,Z425⟩,⟨(R u71 Z1153 71),Z3983,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1851 100),Z2425⟩,⟨⟨Z613,Z3488,Z613,Z613⟩,⟨(R u28 (R u27 Z1382 27) 28),Z4082,(R u28 (R u27 Z1382 27) 28),(R u28 (R u27 Z1382 27) 28)⟩,(R u120 (R u100 Z2043 100) 120),Z2571⟩,⟨⟨Z778,Z3754,Z778,Z778⟩,Z1518,Z2219,(R u53 Z2706 53)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u121 Z3037 121),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1005,Z3922,Z1005,Z1005⟩,Z1710,Z2362⟩,⟨⟨Z466,Z3306,Z466,Z466⟩,⟨(R u120 Z1207 120),Z4003,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u6 Z1909 6),Z2463⟩,⟨⟨(R u6 Z650 6),Z3566,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1434,Z4114,Z1434,Z1434⟩,Z2086,(R Z2615 u59 59)⟩,⟨⟨(R u65 Z824 65),Z3789,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1541 27),Z2250,Z2771⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3178,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1063 6),Z3943,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1760,Z2382⟩,⟨⟨(R Z521 u91 91),Z3335,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u121 Z1261 121),Z4025,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1947 70),Z2485⟩,⟨⟨(R u7 Z691 7),Z3635,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1468,Z4134,Z1468,Z1468⟩,(R Z2141 u58 58),Z2645⟩,⟨⟨Z860,Z3837,Z860,Z860⟩,(R Z1582 u91 91),(R u100 Z2266 100),Z2823⟩⟩⟩,⟨⟨⟨⟨Z35,(R u120 Z2899 120),Z35,Z35⟩,⟨Z902,Z3880,Z902,Z902⟩,(R Z1634 u92 92),(R Z2325 u125 125)⟩,⟨⟨(R u1 Z386 1),(R (R Z3237 u59 59) u61 61),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1122 7),Z3967,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1833 100),Z2411⟩,⟨⟨(R Z579 u92 92),Z3424,(R Z579 u92 92),(R Z579 u92 92)⟩,⟨(R u28 (R u27 Z1325 27) 28),Z4053,(R u28 (R u27 Z1325 27) 28),(R u28 (R u27 Z1325 27) 28)⟩,(R u71 Z1997 71),Z2547⟩,⟨⟨Z739,Z3713,Z739,Z739⟩,Z1499,Z2185,(R u120 (R u100 Z2685 100) 120)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u28 Z966 28),Z3906,(R u28 Z966 28),(R u28 Z966 28)⟩,(R u65 Z1673 65),Z2342⟩,⟨⟨Z440,Z3294,Z440,Z440⟩,⟨Z1163,Z3989,Z1163,Z1163⟩,(R u53 Z1866 53),Z2431⟩,⟨⟨Z622,Z3500,Z622,Z622⟩,⟨(R u28 Z1386 28),Z4088,(R u28 Z1386 28),(R u28 Z1386 28)⟩,(R u120 Z2051 120),Z2586⟩,⟨⟨Z787,Z3759,Z787,Z787⟩,Z1523,Z2223,(R u53 Z2713 53)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u28 Z3072 28),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u53 Z1019 53),Z3926,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u100 Z1721 100),Z2367⟩,⟨⟨Z473,(R u120 Z3310 120),Z473,Z473⟩,⟨(R u57 Z1223 57),Z4011,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1918 6),Z2467⟩,⟨⟨(R u70 Z664 70),Z3589,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1445,Z4120,Z1445,Z1445⟩,(R u121 Z2100 121),Z2621⟩,⟨⟨(R u65 Z832 65),Z3795,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1549,(R u100 Z2254 100),(R u120 Z2792 120)⟩⟩,⟨⟨⟨Z315,(R (R Z3182 u61 61) u64 64),Z315,Z315⟩,⟨(R u6 Z1076 6),Z3947,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1773 100),Z2386⟩,⟨⟨Z527,Z3372,Z527,Z527⟩,⟨(R u28 Z1272 28),Z4031,(R u28 Z1272 28),(R u28 Z1272 28)⟩,Z1952,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z700 7),Z3651,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1478 u125 125),Z4140,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2154,Z2651⟩,⟨⟨Z873,Z3854,Z873,Z873⟩,(R Z1586 u91 91),Z2272,(R u120 Z2839 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2858 u117 117),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z3862,Z882,Z882⟩,(R u28 Z1599 28),(R Z2297 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3205 u122 122) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1089 70),Z3954,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1780 100),Z2392⟩,⟨⟨Z554,Z3380,Z554,Z554⟩,⟨(R Z1294 u58 58),Z4038,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1968 7),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z714 71),Z3689,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1483,Z4147,Z1483,Z1483⟩,Z2165,(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2904 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z916 27),Z3885,(R u27 Z916 27),(R u27 Z916 27)⟩,(R Z1639 u92 92),Z2330⟩,⟨⟨(R u65 Z405 65),Z3255,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1139 71),Z3976,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1841 100),Z2416⟩,⟨⟨Z590,Z3446,Z590,Z590⟩,⟨(R (R u27 Z1348 27) u59 59),Z4060,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u71 Z2004 71),Z2560⟩,⟨⟨Z755,Z3722,Z755,Z755⟩,Z1510,(R Z2196 u59 59),(R u120 (R u100 Z2690 100) 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u121 Z2943 121),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z998 u92 92),Z3913,(R Z998 u92 92),(R Z998 u92 92)⟩,(R u65 Z1682 65),Z2351⟩,⟨⟨Z451,(R u120 Z3299 120),Z451,Z451⟩,⟨(R u120 Z1193 120),Z3996,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1883,(R Z2456 u64 64)⟩,⟨⟨Z633,Z3531,Z633,Z633⟩,⟨(R u28 Z1391 28),Z4094,(R u28 Z1391 28),(R u28 Z1391 28)⟩,(R u57 Z2072 57),(R Z2593 u122 122)⟩,⟨⟨(R u1 Z798 1),Z3776,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1532,Z2230,Z2753⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3099 u122 122),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,Z3935,Z1035,Z1035⟩,(R u100 Z1730 100),Z2374⟩,⟨⟨(R u27 Z490 27),Z3320,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4016,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u6 Z1925 6),Z2473⟩,⟨⟨(R u70 Z674 70),Z3596,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1454 u61 61),Z4125,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u121 Z2109 121),Z2638⟩,⟨⟨Z845,Z3809,Z845,Z845⟩,Z1563,Z2259,(R Z2804 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2889 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,Z3873,Z892,Z892⟩,Z1621,(R Z2302 u61 61)⟩,⟨⟨(R u1 Z370 1),(R Z3210 u122 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1097 70),Z3960,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1798,Z2396⟩,⟨⟨Z564,Z3386,Z564,Z564⟩,⟨(R Z1316 u92 92),Z4042,(R Z1316 u92 92),(R Z1316 u92 92)⟩,(R u7 Z1976 7),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z723 71),Z3696,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1487,Z4155,Z1487,Z1487⟩,(R Z2169 u122 122),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2908 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,Z3898,Z931,Z931⟩,(R u1 Z1650 1),Z2334⟩,⟨⟨(R u65 Z412 65),(R Z3259 u125 125),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1148 71),Z3980,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1848 100),Z2421⟩,⟨⟨(R Z602 u5 5),Z3479,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u28 (R u27 Z1379 27) 28),Z4079,(R u28 (R u27 Z1379 27) 28),(R u28 (R u27 Z1379 27) 28)⟩,(R u100 Z2038 100),(R Z2566 u58 58)⟩,⟨⟨Z772,Z3737,Z772,Z772⟩,Z1514,Z2214,(R u53 Z2701 53)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 Z3027 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1002 u92 92),Z3919,(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1693,Z2359⟩,⟨⟨Z459,Z3303,Z459,Z459⟩,⟨Z1200,Z4000,Z1200,Z1200⟩,(R (R Z1903 u69 69) u117 117),(R Z2460 u64 64)⟩,⟨⟨(R u6 Z642 6),Z3550,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u28 Z1395 28),Z4100,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R u57 Z2080 57),Z2601⟩,⟨⟨(R u1 Z811 1),Z3784,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1536,Z2239,(R u53 Z2761 53)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3103 u92 92),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1055 u69 69) u117 117),Z3940,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,Z1744,Z2379⟩,⟨⟨Z504,Z3328,Z504,Z504⟩,⟨(R u121 Z1251 121),Z4022,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1941 70),Z2482⟩,⟨⟨Z682,Z3620,Z682,Z682⟩,⟨Z1460,Z4131,Z1460,Z1460⟩,Z2124,Z2642⟩,⟨⟨Z854,Z3830,Z854,Z854⟩,Z1575,(R u100 Z2263 100),(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2894 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z3877,Z897,Z897⟩,Z1628,Z2309⟩,⟨⟨(R u1 Z379 1),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1103 70),Z3964,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1829 100),Z2404⟩,⟨⟨(R Z576 u92 92),Z3415,(R Z576 u92 92),(R Z576 u92 92)⟩,⟨(R Z1320 u122 122),Z4049,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1991 71),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z730 71),Z3708,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1494,Z4166,Z1494,Z1494⟩,Z2177,Z2682⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2926 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z949 u91 91),Z3903,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u1 Z1658 1),Z2339⟩,⟨⟨Z431,Z3291,Z431,Z431⟩,⟨(R u71 Z1155 71),Z3984,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1852,Z2427⟩,⟨⟨Z616,Z3489,Z616,Z616⟩,⟨(R u28 (R u27 Z1383 27) 28),Z4083,(R u28 (R u27 Z1383 27) 28),(R u28 (R u27 Z1383 27) 28)⟩,(R u120 Z2045 120),Z2573⟩,⟨⟨Z781,Z3756,Z781,Z781⟩,Z1519,Z2220,(R u53 Z2707 53)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z3039 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u53 Z1008 53),Z3923,(R u53 Z1008 53),(R u53 Z1008 53)⟩,(R Z1715 u36 36),Z2363⟩,⟨⟨Z468,(R u120 Z3307 120),Z468,Z468⟩,⟨Z1210,Z4004,Z1210,Z1210⟩,(R u6 Z1912 6),Z2464⟩,⟨⟨(R u6 Z651 6),Z3572,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1436,Z4115,Z1436,Z1436⟩,(R u121 Z2093 121),(R Z2616 u59 59)⟩,⟨⟨(R u65 Z826 65),Z3791,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1543,(R u100 Z2251 100),(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1065 6),Z3944,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1763,Z2383⟩,⟨⟨(R Z524 u91 91),Z3337,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R Z1263 u91 91),Z4026,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u70 Z1949 70),Z2486⟩,⟨⟨(R u7 Z694 7),Z3641,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1475,Z4137,Z1475,Z1475⟩,(R Z2142 u58 58),Z2646⟩,⟨⟨Z863,Z3839,Z863,Z863⟩,(R Z1583 u91 91),(R u100 Z2267 100),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2900 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z903 27),Z3881,(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1635 u92 92),(R Z2326 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3243,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1124 7),Z3968,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1836 100),Z2412⟩,⟨⟨Z580,Z3425,Z580,Z580⟩,⟨(R u28 (R u27 Z1327 27) 28),Z4054,(R u28 (R u27 Z1327 27) 28),(R u28 (R u27 Z1327 27) 28)⟩,(R u71 Z1999 71),Z2548⟩,⟨⟨Z745,Z3716,Z745,Z745⟩,Z1500,(R Z2191 u59 59),(R u120 Z2686 120)⟩⟩,⟨⟨⟨Z188,(R u121 Z2936 121),Z188,Z188⟩,⟨Z978,Z3907,Z978,Z978⟩,(R u65 Z1675 65),Z2343⟩,⟨⟨Z442,(R u120 Z3295 120),Z442,Z442⟩,⟨Z1164,Z3990,Z1164,Z1164⟩,(R u53 Z1869 53),Z2432⟩,⟨⟨Z625,Z3517,Z625,Z625⟩,⟨(R u28 Z1387 28),Z4089,(R u28 Z1387 28),(R u28 Z1387 28)⟩,(R u120 (R u100 Z2054 100) 120),(R Z2588 u122 122)⟩,⟨⟨Z789,Z3760,Z789,Z789⟩,Z1525,Z2224,(R (R u53 Z2721 53) u61 61)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3073 u58 58) u59 59) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u53 Z1022 53),Z3927,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u100 Z1722 100),Z2368⟩,⟨⟨Z474,Z3313,Z474,Z474⟩,⟨(R u57 Z1225 57),Z4012,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1920 6),Z2468⟩,⟨⟨(R u70 Z667 70),Z3591,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1450 u61 61),Z4121,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u121 Z2102 121),Z2627⟩,⟨⟨(R u65 Z834 65),Z3801,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1550,Z2255,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3183 u58 58) u61 61),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1077 6),Z3948,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1774 100),Z2387⟩,⟨⟨Z528,Z3373,Z528,Z528⟩,⟨Z1274,Z4032,Z1274,Z1274⟩,Z1958,(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u7 Z701 7),Z3661,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1479 u125 125),Z4141,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2156,Z2656⟩,⟨⟨Z875,Z3858,Z875,Z875⟩,Z1587,Z2276,(R u120 Z2840 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458539 ok2458539)
