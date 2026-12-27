import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2314595 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 62129722662989) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 3309887) (lf 127005875364007) (lf 127005875364007)) (lf 139101174472877) (lf 8120901719)) (node (node (lf 30238650343447) (lf 141303419363561) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094009381) (lf 3424613) (lf 4094009381) (lf 4094009381)) (lf 5033730115) (lf 1826911)) (node (node (lf 102815008776339) (lf 2072701) (lf 102815008776339) (lf 102815008776339)) (node (lf 450611) (lf 128653061865496) (lf 450611) (lf 450611)) (lf 12101532535098593296392) (lf 15772475619)) (node (node (lf 123705863938201) (lf 3408153) (lf 123705863938201) (lf 123705863938201)) (node (lf 8120705081) (lf 119861129461846) (lf 8120705081) (lf 8120705081)) (lf 53331750412365) (lf 66527500754985))) (node (node (node (lf 1417373) (lf 139104127639757) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678582308) (lf 3375433) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 11732417495893935570974) (lf 136904298930391)) (node (node (lf 118209782145171) (lf 9445818464107209818288) (lf 118209782145171) (lf 118209782145171)) (node (lf 3288719403) (lf 3342701) (lf 3288719403) (lf 3288719403)) (lf 5704818755) (lf 122610245099727)) (node (node (lf 10537361557) (lf 141303956250849) (lf 10537361557) (lf 10537361557)) (node (lf 4094058533) (lf 136350717116456) (lf 4094058533) (lf 4094058533)) (lf 129206509461699) (lf 13134550210374361710628)) (node (node (lf 12013838499) (lf 3457315) (lf 12013838499) (lf 12013838499)) (node (lf 136902151184553) (lf 126458870415456) (lf 136902151184553) (lf 136902151184553)) (lf 5704933443) (lf 132506789404841))) (node (node (node (lf 5570207763) (lf 62129856929871) (lf 5570207763) (lf 5570207763)) (node (lf 8560118009301034123428) (lf 3342675) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1581121) (lf 12765570287405265141786)) (node (node (lf 84628054252200188107210760) (lf 16712130743) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819226795) (lf 3473779) (lf 12819226795) (lf 12819226795)) (lf 1026937276964839618) (lf 15101321425)) (node (node (lf 4228112407) (lf 3350935) (lf 4228112407) (lf 4228112407)) (node (lf 11437260579666835947542) (lf 105565599039546) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1679563) (lf 57731273252903)) (node (node (lf 10773348923201055662114) (lf 3260715) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 105016045559979) (lf 1884262) (lf 105016045559979) (lf 105016045559979)) (lf 1531272257522401300) (lf 61030211084331))) (node (node (node (lf 1946361877) (lf 1080995317913796814) (lf 1946361877) (lf 1946361877)) (node (lf 102815948431523) (lf 3490139) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744817) (lf 14698586269)) (node (node (lf 1269787) (lf 141303956185305) (lf 1269787) (lf 1269787)) (node (lf 11216124835161333678124) (lf 3416479) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 117661570228418) (lf 9445746397715736690848)) (node (node (lf 35736342749209) (lf 3162383) (lf 35736342749209) (lf 35736342749209)) (node (lf 9076626847213796245654) (lf 126456722931776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6375989319) (lf 131407143297191)) (node (node (lf 30239724199971) (lf 3359031) (lf 30239724199971) (lf 30239724199971)) (lf 68723839311931) (lf 122610110881943) (lf 1071986469458690250)))) (node (node (node (node (lf 1597587) (lf 68726792429645) (lf 1597587) (lf 1597587)) (node (lf 1035927981531660455) (lf 3440961) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1135012671898730652) (lf 66526963769429)) (node (node (lf 47832447049751) (lf 132507191877809) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879686315) (lf 3359079) (lf 11879686315) (lf 11879686315)) (lf 5570617411) (lf 53332690001999)) (node (node (lf 837756402579759250) (lf 1711436586065690684) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3959873587) (lf 1245208) (lf 3959873587) (lf 3959873587)) (lf 58829979623499) (lf 15772442787)) (node (node (lf 1008894837821505688) (lf 3522841) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 35737953443865) (lf 128657222615126) (lf 35737953443865) (lf 35737953443865)) (lf 6510223437) (lf 62129454227497))) (node (node (node (lf 385055) (lf 132507057823917) (lf 385055) (lf 385055)) (node (lf 97318121824421) (lf 3490121) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405495) (lf 123709622493337)) (node (node (lf 963870386017198226) (lf 1007699) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 3154468903) (lf 3309935) (lf 3154468903) (lf 3154468903)) (lf 55531042021443) (lf 1008928926708908190)) (node (node (lf 1319069) (lf 1157563659344281824) (lf 1319069) (lf 1319069)) (node (lf 3825508373) (lf 105565330604086) (lf 3825508373) (lf 3825508373)) (lf 1053955576194228418) (lf 128108474425509)) (node (node (lf 12013887651) (lf 3309861) (lf 12013887651) (lf 12013887651)) (node (lf 1116998273120780456) (lf 138553498501216) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 5839151123) (lf 136904835899561))) (node (node (node (lf 10134659219) (lf 61030076833871) (lf 10134659219) (lf 10134659219)) (node (lf 8560118009301034107016) (lf 3473749) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35737953509409) (lf 104576584825607806998102042)) (node (node (lf 101715094462613) (lf 1117028512710705334) (lf 101715094462613) (lf 101715094462613)) (node (lf 16040583343) (lf 3375481) (lf 16040583343) (lf 16040583343)) (lf 6912794691) (lf 123710025179297)) (node (node (lf 10805829783) (lf 3514795) (lf 10805829783) (lf 10805829783)) (node (lf 105015777091763) (lf 123157785346106) (lf 105015777091763) (lf 105015777091763)) (lf 15906513101) (lf 13208364209916567371846)) (node (node (lf 125905692598437) (lf 3457327) (lf 125905692598437) (lf 125905692598437)) (node (lf 105015911276699) (lf 1917034) (lf 105015911276699) (lf 105015911276699)) (lf 118761551593620) (lf 109412288176133265261609002))) (node (node (node (lf 10182981046451145187346) (lf 1076488969238724782) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 129204361715875) (lf 3318163) (lf 129204361715875) (lf 129204361715875)) (lf 141300197728441) (lf 16980386005)) (node (node (lf 32437539397651) (lf 1153058410315186392) (lf 32437539397651) (lf 32437539397651)) (node (lf 106114751783081) (lf 3539325) (lf 106114751783081) (lf 106114751783081)) (lf 5436399685) (lf 6778806339)) (node (node (lf 53328528777241) (lf 3293455) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362543159) (lf 138551351017536) (lf 4362543159) (lf 4362543159)) (lf 14027448523) (lf 9076843046387410583718)) (node (node (lf 10846928735012546469922) (lf 3506487) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 4362575917) (lf 1108007568621101206) (lf 1071985919098699946)))) (node (node (node (node (lf 2751668233) (lf 110016824868412175078228012) (lf 2751668233) (lf 2751668233)) (node (lf 22542605918217) (lf 3547567) (lf 22542605918217) (lf 22542605918217)) (lf 1564735) (lf 66526426865689)) (node (node (lf 87421443301523) (lf 141303419347121) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879686309) (lf 3506535) (lf 11879686309) (lf 11879686309)) (lf 13356277955) (lf 12913153249393756454942)) (node (node (lf 1286173) (lf 16980484285) (lf 1286173) (lf 1286173)) (node (lf 12282388643) (lf 116559507521576) (lf 12282388643) (lf 12282388643)) (lf 12175256455500821782594) (lf 59930162520133)) (node (node (lf 2617548835) (lf 3440925) (lf 2617548835) (lf 2617548835)) (node (lf 94300641436780481776779288) (lf 1753174) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 12396716473473078771788) (lf 8121098345))) (node (node (node (lf 1433759) (lf 139104127590573) (lf 1433759) (lf 1433759)) (node (lf 97318121824393) (lf 3342667) (lf 97318121824393) (lf 97318121824393)) (lf 106115691372703) (lf 1008925627905638552)) (node (node (lf 18143619768341) (lf 679987) (lf 18143619768341) (lf 18143619768341)) (node (lf 7449468967) (lf 3441009) (lf 7449468967) (lf 7449468967)) (lf 55531042086981) (lf 53332690018337)) (node (node (lf 1302559) (lf 3162371) (lf 1302559) (lf 1302559)) (node (lf 1387139474911428628) (lf 123157516910646) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 5167996997) (lf 128108474179749)) (node (node (lf 2751766563) (lf 3375401) (lf 2751766563) (lf 2751766563)) (node (lf 1531963) (lf 131956697071716) (lf 1531963) (lf 1531963)) (lf 1744981) (lf 1080992019110461608))) (node (node (node (lf 12013723795) (lf 13503516619794991923246) (lf 12013723795) (lf 12013723795)) (node (lf 58827831894059) (lf 3408215) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238511067168) (lf 122610245001371)) (node (node (lf 119309428007063) (lf 206716306915384) (lf 119309428007063) (lf 119309428007063)) (node (lf 62125695688745) (lf 3473785) (lf 62125695688745) (lf 62125695688745)) (lf 56630151012419) (lf 15101272273)) (node (node (lf 12819095707) (lf 3211529) (lf 12819095707) (lf 12819095707)) (node (lf 105015777091735) (lf 131953878499386) (lf 105015777091735) (lf 105015777091735)) (lf 1695823) (lf 13208364209366475784230)) (node (node (lf 125355869667493) (lf 3244337) (lf 125355869667493) (lf 125355869667493)) (node (lf 855787295844221082) (lf 138555109113976) (lf 855787295844221082) (lf 855787295844221082)) (lf 52232641372183) (lf 109412288176132714901618730))) (node (node (node (lf 117108525703317) (lf 13577312605488510992432) (lf 117108525703317) (lf 117108525703317)) (node (lf 1053937981860438178) (lf 3440993) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7121298999747529801888) (lf 16980287693)) (node (node (lf 50031738707987) (lf 1153058409375531192) (lf 50031738707987) (lf 50031738707987)) (node (lf 132503030833321) (lf 102264782405656) (lf 132503030833321) (lf 132503030833321)) (lf 5973352519) (lf 6913024035)) (node (node (lf 10625756950164884652056) (lf 3178773) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35737953558569) (lf 123159530176596) (lf 35737953558569) (lf 35737953558569)) (lf 13893198023) (lf 62129454243941)) (node (node (lf 100616656707747) (lf 3391803) (lf 100616656707747) (lf 100616656707747)) (lf 8389107757) (lf 1777753) (lf 62129722712141)))) (node (node (node (node (lf 368669) (lf 132507057873069) (lf 368669) (lf 368669)) (node (lf 57727649128485) (lf 3178821) (lf 57727649128485) (lf 57727649128485)) (lf 35738356211759) (lf 8120901657)) (node (node (lf 118208171548823) (lf 132506789224625) (lf 118208171548823) (lf 118208171548823)) (node (lf 15906218149) (lf 3457387) (lf 15906218149) (lf 15906218149)) (lf 15235342531) (lf 123710025195727)) (node (node (lf 4093911069) (lf 141304224751809) (lf 4093911069) (lf 4093911069)) (node (lf 837769598262853778) (lf 125355600674856) (lf 837769598262853778) (lf 837769598262853778)) (lf 120410416455883) (lf 57731139018789)) (node (node (lf 6644129827) (lf 3244321) (lf 6644129827) (lf 6644129827)) (node (lf 101717107875993) (lf 128657491050586) (lf 101717107875993) (lf 101717107875993)) (lf 131955422773452) (lf 132506789404901))) (node (node (node (lf 1204243) (lf 9298226494919463764140) (lf 1204243) (lf 1204243)) (node (lf 128105521160357) (lf 3408207) (lf 128105521160357) (lf 128105521160357)) (lf 864796144299327646) (lf 1794139)) (node (node (lf 18143619751945) (lf 1859763) (lf 18143619751945) (lf 18143619751945)) (node (lf 11879702695) (lf 3539313) (lf 11879702695) (lf 11879702695)) (lf 125908377182403) (lf 1585320401457250336)) (node (node (lf 6375612447) (lf 3227907) (lf 6375612447) (lf 6375612447)) (node (lf 30239992635415) (lf 131953610063926) (lf 30239992635415) (lf 30239992635415)) (lf 7315497029) (lf 1044961022799544484)) (node (node (lf 3020234789) (lf 3506473) (lf 3020234789) (lf 3020234789)) (node (lf 94905178124558541550665770) (lf 128658296356966) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 48933972254741) (lf 1925227))) (node (node (node (lf 1677893651) (lf 132507192058063) (lf 1677893651) (lf 1677893651)) (node (lf 10994736881380318609451) (lf 3539287) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115691389105) (lf 16980386011)) (node (node (lf 7969822190145161576596) (lf 141303956299961) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 62126769446957) (lf 3219847) (lf 62126769446957) (lf 62126769446957)) (lf 118211393151171) (lf 15101206689)) (node (node (lf 14966841503) (lf 3244301) (lf 14966841503) (lf 14966841503)) (node (lf 105015642742935) (lf 116561118134336) (lf 105015642742935) (lf 105015642742935)) (lf 7449747535) (lf 131407277777095)) (node (node (lf 56627600613411) (lf 3424565) (lf 56627600613411) (lf 56627600613411)) (lf 1548349) (lf 12617969311018801217558) (lf 130307900137643))) (node (node (node (lf 116558702772373) (lf 13577312604388730732592) (lf 116558702772373) (lf 116558702772373)) (node (lf 3020251173) (lf 3539297) (lf 3020251173) (lf 3020251173)) (lf 9445602264933327044768) (lf 1135030266031145116)) (node (node (lf 120407194837147) (lf 8255266907) (lf 120407194837147) (lf 120407194837147)) (node (lf 1080961229026328744) (lf 119856968712216) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 12101532535098593296452) (lf 15504023779)) (node (node (lf 106113677910169) (lf 3211543) (lf 106113677910169) (lf 106113677910169)) (node (lf 66524279136297) (lf 131955623329876) (lf 66524279136297) (lf 66524279136297)) (lf 16040714439) (lf 66528037642343)) (node (node (lf 127005875314855) (lf 3277117) (lf 127005875314855) (lf 127005875314855)) (lf 106115557187741) (lf 48934106603545) (lf 59930565189677))))) (node (node (node (node (node (lf 548883) (lf 62129722662957) (lf 548883) (lf 548883)) (node (lf 819750800968704162) (lf 3350935) (lf 819750800968704162) (lf 819750800968704162)) (lf 139101174472861) (lf 5973401625)) (node (node (lf 47830836387863) (lf 132507192074449) (lf 47830836387863) (lf 47830836387863)) (node (lf 7315234853) (lf 3457381) (lf 7315234853) (lf 7315234853)) (lf 5570601027) (lf 53332690034775)) (node (node (lf 120407194820755) (lf 208915598884972) (lf 120407194820755) (lf 120407194820755)) (node (lf 483379) (lf 131951596797976) (lf 483379) (lf 483379)) (lf 12101532535098593280008) (lf 15504007363)) (node (node (lf 123708011454621) (lf 3424537) (lf 123708011454621) (lf 123708011454621)) (node (lf 3825541145) (lf 123159664394326) (lf 3825541145) (lf 3825541145)) (lf 6510223439) (lf 7047274537))) (node (node (node (lf 1679517) (lf 139104127639725) (lf 1679517) (lf 1679517)) (node (lf 89464347826474012186542088) (lf 3408201) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 11732417495893935505438) (lf 123709622509721)) (node (node (lf 118209782210711) (lf 9445818464106941382832) (lf 118209782210711) (lf 118209782210711)) (node (lf 3288719399) (lf 3162479) (lf 3288719399) (lf 3288719399)) (lf 6778560579) (lf 122610245099679)) (node (node (lf 12684861595) (lf 141303956250817) (lf 12684861595) (lf 12684861595)) (node (lf 4094058517) (lf 138549740404776) (lf 4094058517) (lf 4094058517)) (lf 129207314800843) (lf 13134568226422339960868)) (node (node (lf 11476983971) (lf 3178789) (lf 11476983971) (lf 11476983971)) (node (lf 136902151184537) (lf 128657893703776) (lf 136902151184537) (lf 136902151184537)) (lf 5704933395) (lf 136904835915945))) (node (node (node (lf 1812127763) (lf 62129856929839) (lf 1812127763) (lf 1812127763)) (node (lf 8560081976655523119240) (lf 3375445) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356260913) (lf 12765696389844703002650)) (node (node (lf 84628054252200188107194376) (lf 16577781975) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16040452267) (lf 3506547) (lf 16040452267) (lf 16040452267)) (lf 125358554316997) (lf 17248821471)) (node (node (lf 6375596055) (lf 3416479) (lf 6375596055) (lf 6375596055)) (node (lf 11437233557518980268054) (lf 116560715481146) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15906480331) (lf 61029808365639)) (node (node (lf 95119098552483) (lf 3309867) (lf 95119098552483) (lf 95119098552483)) (node (lf 105016045559963) (lf 131957099724906) (lf 105016045559963) (lf 105016045559963)) (lf 14564368581) (lf 61030076801099))) (node (node (node (lf 46731190542357) (lf 1080995317913796782) (lf 46731190542357) (lf 46731190542357)) (node (lf 129204227498147) (lf 3162463) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744801) (lf 16980336845)) (node (node (lf 17044376608787) (lf 141303956185273) (lf 17044376608787) (lf 17044376608787)) (node (lf 97318524526761) (lf 3441021) (lf 97318524526761) (lf 97318524526761)) (lf 126457663250626) (lf 1859683)) (node (node (lf 53328528793625) (lf 3211535) (lf 53328528793625) (lf 53328528793625)) (node (lf 9076653869361651826838) (lf 128655746220096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7449731143) (lf 9076870068535266394310)) (node (node (lf 56628003266595) (lf 3408183) (lf 56628003266595) (lf 56628003266595)) (lf 4094124077) (lf 122609976533143) (lf 1071986469458690218)))) (node (node (node (node (lf 1597603) (lf 68726792429613) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652258) (lf 3473729) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 9298023808194401632412) (lf 53332287332377)) (node (node (lf 10256632915856673923090) (lf 141303419347177) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 11611234469) (lf 3408231) (lf 11611234469) (lf 11611234469)) (lf 6644359235) (lf 53332690001951)) (node (node (lf 981871590655615122) (lf 208915598770236) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3691405347) (lf 100066832859176) (lf 3691405347) (lf 3691405347)) (lf 50033081278531) (lf 8634112179769926238370)) (node (node (lf 1008911880453079196) (lf 3162395) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 66524816023593) (lf 131955757547606) (lf 66524816023593) (lf 66524816023593)) (lf 7583965261) (lf 8121032805))) (node (node (node (lf 647199) (lf 139104396091597) (lf 647199) (lf 647199)) (node (lf 101716168335525) (lf 3539273) (lf 101716168335525) (lf 101716168335525)) (lf 106115691405487) (lf 136903762026649)) (node (node (lf 963870386419859607) (lf 1007667) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228243499) (lf 3342703) (lf 4228243499) (lf 4228243499)) (lf 5704884293) (lf 1008928926440472734)) (node (node (lf 12684861589) (lf 1157563659344150720) (lf 12684861589) (lf 12684861589)) (node (lf 4093943829) (lf 116560447045686) (lf 4093943829) (lf 4093943829)) (lf 1053962173398221003) (lf 130307497681093)) (node (node (lf 15235113123) (lf 3162407) (lf 15235113123) (lf 15235113123)) (node (lf 1116998273120780440) (lf 1835104) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 6107586627) (lf 136905372803241))) (node (node (node (lf 10403094675) (lf 61030076833839) (lf 10403094675) (lf 10403094675)) (node (lf 1400875) (lf 3490133) (lf 1400875) (lf 1400875)) (lf 96716463925156082222497824) (lf 14967070923)) (node (node (lf 101715631349911) (lf 2039929) (lf 101715631349911) (lf 101715631349911)) (node (lf 8781505959783715651750) (lf 3408249) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5839118407) (lf 141302345490641)) (node (node (lf 12819112095) (lf 3547567) (lf 12819112095) (lf 12819112095)) (node (lf 101717107957927) (lf 125356808634426) (lf 101717107957927) (lf 101717107957927)) (lf 1679557) (lf 13208364209916567371814)) (node (node (lf 94569275629730) (lf 3506479) (lf 94569275629730) (lf 94569275629730)) (node (lf 105015911211163) (lf 136355548954736) (lf 105015911211163) (lf 105015911211163)) (lf 1761367) (lf 109411845445267746617638954))) (node (node (node (lf 86321931657363) (lf 1974385) (lf 86321931657363) (lf 86321931657363)) (node (lf 129205167055019) (lf 3342687) (lf 129205167055019) (lf 129205167055019)) (lf 141300197728433) (lf 15101239453)) (node (node (lf 50031738724379) (lf 1153058410315186360) (lf 50031738724379) (lf 50031738724379)) (node (lf 132503030849705) (lf 3383707) (lf 132503030849705) (lf 132503030849705)) (lf 5973270597) (lf 6778806307)) (node (node (lf 53330676293661) (lf 3326223) (lf 53330676293661) (lf 53330676293661)) (node (lf 3825655849) (lf 1572928) (lf 3825655849) (lf 3825655849)) (lf 14027448519) (lf 9076870068535266164902)) (node (node (lf 10847144907794660253730) (lf 3522871) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 4362575901) (lf 1108004270018969750) (lf 1941613)))) (node (node (node (node (lf 145138219417609) (lf 132507057873125) (lf 145138219417609) (lf 145138219417609)) (node (lf 57727112241189) (lf 3359043) (lf 57727112241189) (lf 57727112241189)) (lf 35738356244535) (lf 8120967257)) (node (node (lf 100615582834835) (lf 132507057660081) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685025453) (lf 3539303) (lf 12685025453) (lf 12685025453)) (lf 13624713411) (lf 12913153249393488019486)) (node (node (lf 2214830107) (lf 140754468831420) (lf 2214830107) (lf 2214830107)) (node (lf 12282388627) (lf 117659019165736) (lf 12282388627) (lf 12282388627)) (lf 12175328513094859710530) (lf 59930162520101)) (node (node (lf 2885984291) (lf 3490077) (lf 2885984291) (lf 2885984291)) (node (lf 106115288719529) (lf 123159932829786) (lf 106115288719529) (lf 106115288719529)) (lf 132506252353743) (lf 66528037642281))) (node (node (node (lf 1695903) (lf 9298240007368016167116) (lf 1695903) (lf 1695903)) (node (lf 128104447402121) (lf 3440973) (lf 128104447402121) (lf 128104447402121)) (lf 105015911309487) (lf 1117012018962530456)) (node (node (lf 13745439023113) (lf 1666398938913718322) (lf 13745439023113) (lf 13745439023113)) (node (lf 7449600047) (lf 3457393) (lf 7449600047) (lf 7449600047)) (lf 11953940565911115702338) (lf 53332689952801)) (node (node (lf 2214846491) (lf 3187075) (lf 2214846491) (lf 2214846491)) (node (lf 1387141673934684180) (lf 125356540198966) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 7315497035) (lf 130307497435301)) (node (node (lf 55528088969251) (lf 3408169) (lf 55528088969251) (lf 55528088969251)) (node (lf 34638710399003) (lf 136354743648356) (lf 34638710399003) (lf 34638710399003)) (lf 48933972369477) (lf 1117020816129425576))) (node (node (node (lf 12013756563) (lf 132507192090855) (lf 12013756563) (lf 12013756563)) (node (lf 58827831861283) (lf 3424599) (lf 58827831861283) (lf 58827831861283)) (lf 11806208974138999439392) (lf 122060489179290)) (node (node (lf 119309428007061) (lf 1693419987324829752) (lf 119309428007061) (lf 119309428007061)) (node (lf 62126769446959) (lf 3506553) (lf 62126769446959) (lf 62126769446959)) (lf 56630687883331) (lf 17248821465)) (node (node (lf 14966579355) (lf 3227913) (lf 14966579355) (lf 14966579355)) (node (lf 101717107859607) (lf 136351925076026) (lf 101717107859607) (lf 101717107859607)) (lf 5436465227) (lf 128108608643271)) (node (node (lf 1368103) (lf 3309873) (lf 1368103) (lf 1368103)) (node (lf 855787295844155546) (lf 2031736) (lf 855787295844155546) (lf 855787295844155546)) (lf 12617996333166656897094) (lf 131407546245323))) (node (node (node (lf 85772108734610) (lf 111225344864161882050265136) (lf 85772108734610) (lf 85772108734610)) (node (lf 1053944579064430763) (lf 3473761) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933595545776) (lf 16980287645)) (node (node (lf 10404224882845128286226) (lf 8389615723) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132504104607917) (lf 105563317338136) (lf 132504104607917) (lf 132504104607917)) (lf 5436399625) (lf 7181459523)) (node (node (lf 10625756967207516225564) (lf 3227925) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35737953558553) (lf 125358553464916) (lf 35737953558553) (lf 35737953558553)) (lf 14966972619) (lf 66527500755045)) (node (node (lf 127004935774371) (lf 3440955) (lf 127004935774371) (lf 127004935774371)) (lf 8389107741) (lf 53332287348821) (lf 62129722712109)))) (node (node (node (node (lf 630813) (lf 139104127639781) (lf 630813) (lf 630813)) (node (lf 31338833158153) (lf 3227973) (lf 31338833158153) (lf 31338833158153)) (lf 35738356211743) (lf 123709622509781)) (node (node (lf 118209782161559) (lf 9445818464107210014928) (lf 118209782161559) (lf 118209782161559)) (node (lf 15906349229) (lf 3178861) (lf 15906349229) (lf 15906349229)) (lf 15235375299) (lf 123710025195679)) (node (node (lf 4093878293) (lf 141304224686305) (lf 4093878293) (lf 4093878293)) (node (lf 4094107699) (lf 126455112319016) (lf 4094107699) (lf 4094107699)) (lf 120410282221763) (lf 59930162274341)) (node (node (lf 87650737709102135901454371) (lf 3277089) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 136901614297257) (lf 131956025983066) (lf 136901614297257) (lf 136901614297257)) (lf 131956429430988) (lf 136904835916005))) (node (node (node (lf 1543675923) (lf 9298240007367613317292) (lf 1543675923) (lf 1543675923)) (node (lf 128105521225897) (lf 3457359) (lf 128105521225897) (lf 128105521225897)) (lf 864796144299262110) (lf 52232909905947)) (node (node (lf 31338296188937) (lf 16510632114) (lf 31338296188937) (lf 31338296188937)) (node (lf 12819243183) (lf 3359091) (lf 12819243183) (lf 12819243183)) (lf 125908377247941) (lf 12986944728738332016672)) (node (node (lf 2080595991) (lf 3260675) (lf 2080595991) (lf 2080595991)) (node (lf 34638307581975) (lf 136351656640566) (lf 34638307581975) (lf 34638307581975)) (lf 12249124497688531386436) (lf 1062975421309026468)) (node (node (lf 55528357437477) (lf 3522857) (lf 55528357437477) (lf 55528357437477)) (node (lf 94905178124558541550665754) (lf 131956831289446) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1531272257522516036) (lf 61030211084387))) (node (node (node (lf 1946329107) (lf 132507192058031) (lf 1946329107) (lf 1946329107)) (node (lf 10994736881380184383522) (lf 3359067) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 106115691389089) (lf 15101288605)) (node (node (lf 7969822186296669536392) (lf 136905775456473) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 62126769446953) (lf 3309947) (lf 62126769446953) (lf 62126769446953)) (lf 127007486173379) (lf 17248821409)) (node (node (lf 8191210140627843104918) (lf 3260685) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7010591510958326464662) (lf 117660629778496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 5302214727) (lf 135805324288167)) (node (node (lf 30239724216359) (lf 3473717) (lf 30239724216359) (lf 30239724216359)) (lf 4362575931) (lf 12617996333166656798742) (lf 131407411962059))) (node (node (node (lf 1237015) (lf 132507192107241) (lf 1237015) (lf 1237015)) (node (lf 3288703013) (lf 3309923) (lf 3288703013) (lf 3288703013)) (lf 9445602263833815416992) (lf 1135030266031079580)) (node (node (lf 102814874558611) (lf 8255266875) (lf 102814874558611) (lf 102814874558611)) (node (lf 1080969475564880044) (lf 123155503644696) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 12101460473105837752328) (lf 15772459235)) (node (node (lf 123705863954585) (lf 3227927) (lf 123705863954585) (lf 123705863954585)) (node (lf 66524279136281) (lf 136353669906516) (lf 66524279136281) (lf 66524279136281)) (lf 16040845519) (lf 7584161895)) (node (node (lf 100617059360931) (lf 3162431) (lf 100617059360931) (lf 100617059360931)) (lf 139101174472891) (lf 6510288983) (lf 68726792478797))))) (node (node (node (node (node (lf 141841429446674) (lf 68727060930637) (lf 141841429446674) (lf 141841429446674)) (node (lf 1035923583082487970) (lf 3375425) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 864795044787617948) (lf 66526426882073)) (node (node (lf 47832447000599) (lf 132507192074417) (lf 47832447000599) (lf 47832447000599)) (node (lf 7315365933) (lf 3506533) (lf 7315365933) (lf 7315365933)) (lf 6644342851) (lf 53332690034767)) (node (node (lf 120409073901723) (lf 1711436586065690684) (lf 120409073901723) (lf 120409073901723)) (node (lf 417827) (lf 136349643374616) (lf 417827) (lf 417827)) (lf 1663051) (lf 15504007331)) (node (node (lf 123708011454617) (lf 3473689) (lf 123708011454617) (lf 123708011454617)) (node (lf 8120639529) (lf 125358687682646) (lf 8120639529) (lf 8120639529)) (lf 7583965263) (lf 66528037642341))) (node (node (node (lf 1679533) (lf 139104396091621) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678582280) (lf 3424585) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11732417495893667069982) (lf 136903762043033)) (node (node (lf 819742003801809042) (lf 9445818463007429755056) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228259887) (lf 3244399) (lf 4228259887) (lf 4228259887)) (lf 46734412128323) (lf 1008928926708973774)) (node (node (lf 1286299) (lf 141303956119745) (lf 1286299) (lf 1286299)) (node (lf 3422855189) (lf 1376296) (lf 3422855189) (lf 3422855189)) (lf 129207314768067) (lf 130307766132963)) (node (node (lf 12013854883) (lf 3195173) (lf 12013854883) (lf 12013854883)) (node (lf 136901614182553) (lf 131956428636256) (lf 136901614182553) (lf 136901614182553)) (lf 6107619411) (lf 136905372803301))) (node (node (node (lf 5570224147) (lf 62129856897103) (lf 5570224147) (lf 5570224147)) (node (lf 8560118005452542083208) (lf 3391829) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356260897) (lf 12765696389844702937114)) (node (node (lf 88520954929301) (lf 16577781943) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819226791) (lf 3539315) (lf 12819226791) (lf 12819226791)) (lf 1630279) (lf 15101321377)) (node (node (lf 6375858207) (lf 3449251) (lf 6375858207) (lf 6375858207)) (node (lf 11437260579666835849238) (lf 117660227125306) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432133) (lf 61029808365607)) (node (node (lf 125905424130211) (lf 3457325) (lf 125905424130211) (lf 125905424130211)) (node (lf 103916399648923) (lf 136355146301546) (lf 103916399648923) (lf 103916399648923)) (lf 14564368533) (lf 61030076801067))) (node (node (node (lf 5704458261) (lf 1080995317913600174) (lf 5704458261) (lf 5704458261)) (node (lf 129205167038635) (lf 3211615) (lf 129205167038635) (lf 129205167038635)) (lf 106115557171377) (lf 16980336797)) (node (node (lf 32437673631771) (lf 141303956054201) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751783085) (lf 3473789) (lf 106114751783085) (lf 106114751783085)) (lf 126458200121538) (lf 6913040483)) (node (node (lf 53330676293663) (lf 3244303) (lf 53330676293663) (lf 53330676293663)) (node (lf 9076653868811560468630) (lf 131954281152576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7449862223) (lf 9076870068535266394278)) (node (node (lf 56628540137507) (lf 3424567) (lf 56628540137507) (lf 56628540137507)) (lf 4094124061) (lf 1108007568621101254) (lf 1071986469458493610)))) (node (node (node (node (lf 13020446866) (lf 110016382146554406048989228) (lf 13020446866) (lf 13020446866)) (node (lf 1384489) (lf 3506497) (lf 1384489) (lf 1384489)) (lf 1135011022429847708) (lf 8120901717)) (node (node (lf 10256777031044749778962) (lf 132507057856721) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12684992683) (lf 3424615) (lf 12684992683) (lf 12684992683)) (lf 6644392003) (lf 52232909938767)) (node (node (lf 981886983952629915) (lf 17249050861) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3959840787) (lf 102265856147496) (lf 3959840787) (lf 3959840787)) (lf 58829979639883) (lf 1876069)) (node (node (lf 1008911880453062808) (lf 3244315) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 66524816023577) (lf 136353804124246) (lf 66524816023577) (lf 66524816023577)) (lf 62128917192781) (lf 66527500738601))) (node (node (node (lf 647215) (lf 139104396091565) (lf 647215) (lf 647215)) (node (lf 92919941079177) (lf 3162443) (lf 92919941079177) (lf 92919941079177)) (lf 106115691405471) (lf 136904298930329)) (node (node (lf 963870386419851410) (lf 811091) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 7449468971) (lf 3375473) (lf 7449468971) (lf 7449468971)) (lf 6778626117) (lf 1843297)) (node (node (lf 1286293) (lf 1157563658807279808) (lf 1286293) (lf 1286293)) (node (lf 1387141674337452068) (lf 117659958689846) (lf 1387141674337452068) (lf 1387141674337452068)) (lf 1679437) (lf 125909316706469)) (node (node (lf 8338730055520019054755) (lf 3211559) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1116994424628641944) (lf 126459138850916) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 6107586579) (lf 1117024664621465828))) (node (node (node (lf 12013707411) (lf 13503521126143666798638) (lf 12013707411) (lf 12013707411)) (node (lf 58827831877675) (lf 3539285) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238779568176) (lf 14967070875)) (node (node (lf 119307817394327) (lf 206716307046488) (lf 119307817394327) (lf 119307817394327)) (node (lf 1450033) (lf 3424633) (lf 1450033) (lf 1450033)) (lf 6912860231) (lf 123710025113761)) (node (node (lf 14966595743) (lf 3383707) (lf 14966595743) (lf 14966595743)) (node (lf 101717107957911) (lf 126456320278586) (lf 101717107957911) (lf 101717107957911)) (lf 15906480325) (lf 13208337187768711561254)) (node (node (lf 125355601207458) (lf 3178801) (lf 125355601207458) (lf 125355601207458)) (node (lf 102816351084699) (lf 138554572243056) (lf 102816351084699) (lf 102816351084699)) (lf 52232641470487) (lf 109412288176133265261412394))) (node (node (node (lf 117108257235091) (lf 62129856946257) (lf 117108257235091) (lf 117108257235091)) (node (lf 129205167022243) (lf 3375457) (lf 129205167022243) (lf 129205167022243)) (lf 141300197695665) (lf 16980385997)) (node (node (lf 50029859659795) (lf 1153058410315055288) (lf 50029859659795) (lf 50029859659795)) (node (lf 132504104607919) (lf 92369177608216) (lf 132504104607919) (lf 132504104607919)) (lf 7047012421) (lf 7181492323)) (node (node (lf 53330676293657) (lf 3358995) (lf 53330676293657) (lf 53330676293657)) (node (lf 3825655833) (lf 117661971955796) (lf 3825655833) (lf 3825655833)) (lf 14966989007) (lf 9076870067985174806694)) (node (node (lf 10847144912193109418018) (lf 3227961) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 8389140541) (lf 9076798002144061472918) (lf 62129722712165)))) (node (node (node (node (lf 1245321) (lf 139104396091627) (lf 1245321) (lf 1245321)) (node (lf 26940786663433) (lf 3457347) (lf 26940786663433) (lf 26940786663433)) (lf 35738356244527) (lf 6510288921)) (node (node (lf 118207768879251) (lf 141303419314385) (lf 118207768879251) (lf 118207768879251)) (node (lf 15906250925) (lf 3391851) (lf 15906250925) (lf 15906250925)) (lf 15235326147) (lf 12913148743045081579550)) (node (node (lf 1946378261) (lf 141304224751857) (lf 1946378261) (lf 1946378261)) (node (lf 12550824099) (lf 119858042454056) (lf 12550824099) (lf 12550824099)) (lf 12175328519692063703115) (lf 55531981545509)) (node (node (lf 2886000675) (lf 3178785) (lf 2886000675) (lf 2886000675)) (node (lf 106115288719513) (lf 125358956118106) (lf 106115288719513) (lf 106115288719513)) (lf 132506252353741) (lf 7584161833))) (node (node (node (lf 1695919) (lf 9298240007368016167084) (lf 1695919) (lf 1695919)) (node (lf 101716705222821) (lf 3490125) (lf 101716705222821) (lf 101716705222821)) (lf 105015911309471) (lf 1117015867454570648)) (node (node (lf 48929945346069) (lf 2023651) (lf 48929945346069) (lf 48929945346069)) (node (lf 91277957943850287122169894) (lf 3482023) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 117111747289283) (lf 1585320401457315920)) (node (node (lf 2214846487) (lf 3195139) (lf 2214846487) (lf 2214846487)) (node (lf 1387141674337337364) (lf 126456051843126) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 5436448837) (lf 1062977070778040516)) (node (node (lf 3020202019) (lf 3424553) (lf 3020202019) (lf 3020202019)) (node (lf 67624193466427) (lf 138553766936676) (lf 67624193466427) (lf 67624193466427)) (lf 48933972369429) (lf 1117024664621465768))) (node (node (node (lf 801725406134829203) (lf 132507192090831) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 10994520702001000833058) (lf 3473751) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691421873) (lf 15101288661)) (node (node (lf 6789122479188201341064) (lf 1693419987324829752) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737416605737) (lf 3539321) (lf 35737416605737) (lf 35737416605737)) (lf 56630687948871) (lf 15101272225)) (node (node (lf 12819095703) (lf 3178765) (lf 12819095703) (lf 12819095703)) (node (lf 105015642841255) (lf 138550948364346) (lf 105015642841255) (lf 105015642841255)) (lf 5436465223) (lf 128108608643239)) (node (node (lf 25841275035683) (lf 3375413) (lf 25841275035683) (lf 25841275035683)) (node (lf 846779546229620890) (lf 2064508) (lf 846779546229620890) (lf 846779546229620890)) (lf 103366625961301253300994070) (lf 131407546245291))) (node (node (node (lf 954848893111279762) (lf 13577312605488510795824) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1053944579064422562) (lf 3490145) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933595545760) (lf 1135030266031145164)) (node (node (lf 10404368998033204142098) (lf 8389615707) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 132504104607913) (lf 116558433779736) (lf 132504104607913) (lf 132504104607913)) (lf 7047012361) (lf 7181459491)) (node (node (lf 106113677910173) (lf 3277077) (lf 106113677910173) (lf 106113677910173)) (node (lf 66524816023607) (lf 126458065109076) (lf 66524816023607) (lf 66524816023607)) (lf 16040714443) (lf 7047274597)) (node (node (lf 100617059377319) (lf 3522875) (lf 100617059377319) (lf 100617059377319)) (lf 95509714830349899919622172) (lf 5973401685) (lf 68726792478821)))) (node (node (node (node (lf 630829) (lf 130307900350669) (lf 630829) (lf 630829)) (node (lf 57727112224777) (lf 3227975) (lf 57727112224777) (lf 57727112224777)) (lf 34638576148527) (lf 136903762043093)) (node (node (lf 100615985488019) (lf 9445818464107210014896) (lf 100615985488019) (lf 100615985488019)) (node (lf 8707709976289488486564) (lf 3195245) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1017924579749298371) (lf 123710025162959)) (node (node (lf 10478020867438799962132) (lf 141304224686273) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 3825623077) (lf 128654135607336) (lf 3825623077) (lf 3825623077)) (lf 129207314784459) (lf 13134568226422340206660)) (node (node (lf 11208532131) (lf 3293473) (lf 11208532131) (lf 11208532131)) (node (lf 136901614297241) (lf 1785946) (lf 136901614297241) (lf 136901614297241)) (lf 5839167571) (lf 128108608659625))) (node (node (node (lf 1812111379) (lf 1957999) (lf 1812111379) (lf 1812111379)) (node (lf 128105521160329) (lf 3342673) (lf 128105521160329) (lf 128105521160329)) (lf 864796144030826654) (lf 50033349713947)) (node (node (lf 84628054252200188107210772) (lf 16712130791) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16040468655) (lf 3391859) (lf 16040468655) (lf 16040468655)) (lf 116561924366530) (lf 1585320401054597152)) (node (node (lf 4228112411) (lf 3293443) (lf 4228112411) (lf 4228112411)) (node (lf 93694038668630720082395158) (lf 138550679928886) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14027432139) (lf 1062977070777794724)) (node (node (lf 6778331173) (lf 3162411) (lf 6778331173) (lf 6778331173)) (node (lf 94905178115550791936065562) (lf 136354877866086) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1531272257522515988) (lf 67627415085163))) (node (node (node (lf 46731190509587) (lf 131407411994831) (lf 46731190509587) (lf 46731190509587)) (node (lf 102816082665643) (lf 3391835) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744825) (lf 14698586317)) (node (node (lf 7969822190145161576584) (lf 136905775456441) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11215908654132681343016) (lf 3375485) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 127008023044291) (lf 123709622460577)) (node (node (lf 1318945) (lf 3293453) (lf 1318945) (lf 1318945)) (node (lf 9076653869361651925158) (lf 119859653066816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6375989323) (lf 128108608413863)) (node (node (lf 56628003282983) (lf 3506485) (lf 56628003282983) (lf 56628003282983)) (lf 35738222026797) (lf 12617996332616565440534) (lf 131407411765419))) (node (node (node (lf 30238247673875) (lf 141303419363565) (lf 30238247673875) (lf 30238247673875)) (node (lf 4094042157) (lf 3375461) (lf 4094042157) (lf 4094042157)) (lf 1597507) (lf 1135026967093543068)) (node (node (lf 120407060603027) (lf 8255135803) (lf 120407060603027) (lf 120407060603027)) (node (lf 1080969475564880040) (lf 125354526933016) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 12101532530699875680264) (lf 15369789635)) (node (node (lf 123708011454623) (lf 3277079) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362543145) (lf 138552693194836) (lf 4362543145) (lf 4362543145)) (lf 8781650092566125297862) (lf 62129454243881)) (node (node (lf 127005338427555) (lf 3211583) (lf 127005338427555) (lf 127005338427555)) (lf 139100906021037) (lf 66526963769431) (lf 68726792478765))))) (node (node (node (node (node (lf 1335443) (lf 68727060930605) (lf 1335443) (lf 1335443)) (node (lf 1035927981128999074) (lf 3408193) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 1135012671898730668) (lf 6510288981)) (node (node (lf 47832446984211) (lf 141303419363505) (lf 47832446984211) (lf 47832446984211)) (node (lf 90673421238059478307651620) (lf 3539301) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5033746499) (lf 53332690034719)) (node (node (lf 120409073868947) (lf 208915598884924) (lf 120409073868947) (lf 120409073868947)) (node (lf 417811) (lf 138548666662936) (lf 417811) (lf 417811)) (lf 50032947060803) (lf 15772442819)) (node (node (lf 864779649745649816) (lf 3490073) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8120639513) (lf 126458199326806) (lf 8120639513) (lf 8120639513)) (lf 62128917192783) (lf 7584161893))) (node (node (node (lf 13691617436) (lf 132507057823949) (lf 13691617436) (lf 13691617436)) (node (lf 89464347826477860678565896) (lf 3457353) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11732412989545260630046) (lf 136904298930389)) (node (node (lf 963857191877664914) (lf 1007715) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 7449485359) (lf 3285391) (lf 7449485359) (lf 7449485359)) (lf 55530505150531) (lf 1008928926708973726)) (node (node (lf 10805813397) (lf 141303419248833) (lf 10805813397) (lf 10805813397)) (node (lf 4094107685) (lf 102266795671606) (lf 4094107685) (lf 4094107685)) (lf 981897982156300482) (lf 128108474425541)) (node (node (lf 15235080355) (lf 3227941) (lf 15235080355) (lf 15235080355)) (node (lf 864792845495894168) (lf 136354475212896) (lf 864792845495894168) (lf 864792845495894168)) (lf 5839151171) (lf 132506789388457))) (node (node (node (lf 82814444134824463330082835) (lf 62129856897071) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8560118009301034123400) (lf 3424597) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356162593) (lf 12765696388194831515674)) (node (node (lf 84122774184073) (lf 16577650871) (lf 84122774184073) (lf 84122774184073)) (node (lf 16040452263) (lf 3252619) (lf 16040452263) (lf 16040452263)) (lf 5839052867) (lf 123710025179345)) (node (node (lf 10805829787) (lf 3482023) (lf 10805829787) (lf 10805829787)) (node (lf 11437260579116744491030) (lf 119859250413626) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1712333) (lf 61029808136231)) (node (node (lf 125905692565667) (lf 3440943) (lf 125905692565667) (lf 125905692565667)) (node (lf 105015911276715) (lf 138554169589866) (lf 105015911276715) (lf 105015911276715)) (lf 14295802005) (lf 109412288176133265261609034))) (node (node (node (lf 5704491029) (lf 1080995317645164718) (lf 5704491029) (lf 5704491029)) (node (lf 102816082649251) (lf 3277151) (lf 102816082649251) (lf 102816082649251)) (lf 106115557171361) (lf 15101239501)) (node (node (lf 50029859676187) (lf 136904835801273) (lf 50029859676187) (lf 50029859676187)) (node (lf 132503030849709) (lf 3506557) (lf 132503030849709) (lf 132503030849709)) (lf 126458200178887) (lf 7181475939)) (node (node (lf 35736342732825) (lf 3260687) (lf 35736342732825) (lf 35736342732825)) (node (lf 1515577) (lf 136352327729216) (lf 1515577) (lf 1515577)) (lf 100949364644900102929465414) (lf 8781695141208057757862)) (node (node (lf 56628540203047) (lf 3473719) (lf 56628540203047) (lf 56628540203047)) (lf 8389107771) (lf 999917878962077846) (lf 1062978719843958954)))) (node (node (node (node (lf 1122313) (lf 110016824881924623630434348) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 3522881) (lf 26940786663461) (lf 26940786663461)) (lf 1135012671898615964) (lf 5973385241)) (node (node (lf 10256777044239291965458) (lf 132507057856689) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 15906218155) (lf 3457383) (lf 15906218155) (lf 15906218155)) (lf 97322144410151951708749891) (lf 52232909938719)) (node (node (lf 981886983818403986) (lf 17249050813) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12550856883) (lf 105564391079976) (lf 12550856883) (lf 12550856883)) (lf 58829979607107) (lf 57731139264549)) (node (node (lf 1335331) (lf 3277083) (lf 1335331) (lf 1335331)) (node (lf 66524279021593) (lf 138552827412566) (lf 66524279021593) (lf 66524279021593)) (lf 7584096337) (lf 7047258153))) (node (node (node (lf 148439304618014) (lf 139104127590605) (lf 148439304618014) (lf 148439304618014)) (node (lf 101716705222823) (lf 3260747) (lf 101716705222823) (lf 101716705222823)) (lf 106115691372719) (lf 1117015867454570708)) (node (node (lf 1253401) (lf 811059) (lf 1253401) (lf 1253401)) (node (lf 4228243495) (lf 3408241) (lf 4228243495) (lf 4228243495)) (lf 6778691653) (lf 53332690018385)) (node (node (lf 1548445) (lf 1157561459784024256) (lf 1548445) (lf 1548445)) (node (lf 1387141674337452052) (lf 119858981978166) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 5436448843) (lf 130307766132933)) (node (node (lf 1351717) (lf 3227943) (lf 1351717) (lf 1351717)) (node (lf 1116998273120665752) (lf 128658162139236) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 102157552558725185994768402) (lf 9150666052579048063144))) (node (node (node (lf 10403111059) (lf 13503521126143398363182) (lf 10403111059) (lf 10403111059)) (node (lf 58827026554915) (lf 3359063) (lf 58827026554915) (lf 58827026554915)) (lf 11806208975238779568160) (lf 14698504347)) (node (node (lf 119307280507017) (lf 206716307046456) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737416622121) (lf 3449251) (lf 35737416622121) (lf 35737416622121)) (lf 6912925767) (lf 141302345490593)) (node (node (lf 10671579287) (lf 3178761) (lf 10671579287) (lf 10671579287)) (node (lf 105015777091751) (lf 128655343566906) (lf 105015777091751) (lf 105015777091751)) (lf 1941709) (lf 13208364209916567142438)) (node (node (lf 125355869642914) (lf 3211569) (lf 125355869642914) (lf 125355869642914)) (node (lf 855787295844221098) (lf 1966192) (lf 855787295844221098) (lf 855787295844221098)) (lf 47834326425623) (lf 109412288167125515646877738))) (node (node (node (lf 117108525670547) (lf 13577312605488510992464) (lf 117108525670547) (lf 117108525670547)) (node (lf 837765199746654370) (lf 3408225) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197695649) (lf 16980385949)) (node (node (lf 50031738740763) (lf 1121531562716496056) (lf 50031738740763) (lf 50031738740763)) (node (lf 106114751766697) (lf 100065759117336) (lf 106114751766697) (lf 106114751766697)) (lf 4765294601) (lf 6913024067)) (node (node (lf 10625612834976808796184) (lf 3522835) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8120639543) (lf 119860995244116) (lf 8120639543) (lf 8120639543)) (lf 16040730831) (lf 1908841)) (node (node (lf 96218610196643) (lf 3359035) (lf 96218610196643) (lf 96218610196643)) (lf 68723839311917) (lf 1108007568553853078) (lf 68727060930667)))) (node (node (node (node (lf 1376393) (lf 132507057873101) (lf 1376393) (lf 1376393)) (node (lf 26940786647049) (lf 3490115) (lf 26940786647049) (lf 26940786647049)) (lf 35738356244511) (lf 66526963769369)) (node (node (lf 100615985504407) (lf 141303419314353) (lf 100615985504407) (lf 100615985504407)) (node (lf 12684992677) (lf 3441003) (lf 12684992677) (lf 12684992677)) (lf 13624729795) (lf 123710025195735)) (node (node (lf 2214830101) (lf 141304224751841) (lf 2214830101) (lf 2214830101)) (node (lf 12550824083) (lf 123156577386536) (lf 12550824083) (lf 12550824083)) (lf 113813212455107) (lf 59930430971941)) (node (node (lf 3422871587) (lf 3211553) (lf 3422871587) (lf 3422871587)) (node (lf 136902151184567) (lf 126458467762266) (lf 136902151184567) (lf 136902151184567)) (lf 123159329751244) (lf 8121032745))) (node (node (node (lf 13825851550) (lf 9298240007368015970476) (lf 13825851550) (lf 13825851550)) (node (lf 128104984289445) (lf 3359055) (lf 128104984289445) (lf 128104984289445)) (lf 864796144299327662) (lf 1117015867454554264)) (node (node (lf 18143619768329) (lf 2023603) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879702699) (lf 3506545) (lf 11879702699) (lf 11879702699)) (lf 125907840311491) (lf 1585320401457315872)) (node (node (lf 4228128799) (lf 3219847) (lf 4228128799) (lf 4228128799)) (node (lf 1499191) (lf 128655075131446) (lf 1499191) (lf 1499191)) (lf 7315529805) (lf 1062977070778040484)) (node (node (lf 6778298403) (lf 3457321) (lf 6778298403) (lf 6778298403)) (node (lf 94902964506261946789871642) (lf 1867876) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 46734814781461) (lf 1117024664621449384))) (node (node (node (lf 1220629) (lf 132507192090799) (lf 1220629) (lf 1220629)) (node (lf 10994736874783114616866) (lf 3490135) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197744829) (lf 15101288653)) (node (node (lf 7969714099905612644488) (lf 141303956300009) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 62125695672361) (lf 3187075) (lf 62125695672361) (lf 62125695672361)) (lf 12027736550504854511682) (lf 17248821457)) (node (node (lf 14966579351) (lf 3195149) (lf 14966579351) (lf 14966579351)) (node (lf 105015642841239) (lf 1523770) (lf 105015642841239) (lf 105015642841239)) (lf 6376005711) (lf 135805726957799)) (node (node (lf 30239321546787) (lf 3391797) (lf 30239321546787) (lf 30239321546787)) (lf 855786745484361882) (lf 12617996333166656897046) (lf 130307900334251))) (node (node (node (lf 116558702747794) (lf 13577312605488242360368) (lf 116558702747794) (lf 116558702747794)) (node (lf 1417261) (lf 3514795) (lf 1417261) (lf 1417261)) (lf 9445602264933595480224) (lf 1008926177527169180)) (node (node (lf 102815008792731) (lf 8389615675) (lf 102815008792731) (lf 102815008792731)) (node (lf 864788446912544936) (lf 117657945423896) (lf 864788446912544936) (lf 864788446912544936)) (lf 5436383241) (lf 106993846205060452603936802)) (node (node (lf 123705863954589) (lf 3162391) (lf 123705863954589) (lf 123705863954589)) (node (lf 31339772715033) (lf 128657088397396) (lf 31339772715033) (lf 31339772715033)) (lf 14966972615) (lf 57731273498665)) (node (node (lf 127005338443943) (lf 3178813) (lf 127005338443943) (lf 127005338443943)) (lf 106115557187757) (lf 66526426882133) (lf 59930565189709)))) (node (node (node (node (lf 147339658756124) (lf 130307900350637) (lf 147339658756124) (lf 147339658756124)) (node (lf 89462576903014139050622984) (lf 3342663) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 34638576148511) (lf 119311441764505)) (node (node (lf 118208171532435) (lf 8892402629997261095088) (lf 118208171532435) (lf 118208171532435)) (node (lf 1433647) (lf 3309933) (lf 1433647) (lf 1433647)) (lf 1613893) (lf 123710025162911)) (node (node (lf 10805813403) (lf 141304224555201) (lf 10805813403) (lf 10805813403)) (node (lf 3825623061) (lf 131952670539816) (lf 3825623061) (lf 3825623061)) (lf 120410416439491) (lf 13134568226422340206628)) (node (node (lf 11476967587) (lf 3359011) (lf 11476967587) (lf 11476967587)) (node (lf 106115288604825) (lf 125359358771296) (lf 106115288604825) (lf 106115288604825)) (lf 6107603027) (lf 136905372803303))) (node (node (node (lf 3422724115) (lf 62129856929895) (lf 3422724115) (lf 3422724115)) (node (lf 6789194545579406164104) (lf 3227987) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 860289795624386718) (lf 12765696389844703002698)) (node (node (lf 84628054252196339615170568) (lf 16712130775) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11745452199) (lf 3424627) (lf 11745452199) (lf 11745452199)) (lf 125358017388738) (lf 15101321433)) (node (node (lf 6375596059) (lf 3326211) (lf 6375596059) (lf 6375596059)) (node (lf 11437260579666835947558) (lf 1490998) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 13758980293) (lf 1892455)) (node (node (lf 6778363941) (lf 3244331) (lf 6778363941) (lf 6778363941)) (node (lf 105016045559987) (lf 138553901154406) (lf 105016045559987) (lf 105016045559987)) (lf 12544182333624451366932) (lf 61030211084363))) (node (node (node (lf 5704425491) (lf 131407411994799) (lf 5704425491) (lf 5704425491)) (node (lf 129204361732267) (lf 3440987) (lf 129204361732267) (lf 129204361732267)) (lf 106115691323553) (lf 16980336853)) (node (node (lf 7969822190145161560200) (lf 136905775325369) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11216124826914795126824) (lf 3391869) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 127008023109831) (lf 141302345441441)) (node (node (lf 53328528793629) (lf 3326221) (lf 53328528793629) (lf 53328528793629)) (node (lf 9076653869361651925142) (lf 125357211287616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7449731147) (lf 135805726941351)) (node (node (lf 56628540153895) (lf 3522869) (lf 56628540153895) (lf 56628540153895)) (lf 35738222026781) (lf 122610110881991) (lf 129207851638955))) (node (node (node (lf 47830433718291) (lf 132507192107185) (lf 47830433718291) (lf 47830433718291)) (node (lf 7315267629) (lf 3391845) (lf 7315267629) (lf 7315267629)) (lf 4765294659) (lf 1135030265628426396)) (node (node (lf 120409073885339) (lf 13946297033705294348346) (lf 120409073885339) (lf 120409073885339)) (node (lf 1466419) (lf 126454038577176) (lf 1466419) (lf 1466419)) (lf 12101532535097922191368) (lf 15369789603)) (node (node (lf 106113677893785) (lf 3375385) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362543129) (lf 1736788) (lf 4362543129) (lf 4362543129)) (lf 1712209) (lf 8121032807)) (node (node (lf 127005875298467) (lf 3277119) (lf 127005875298467) (lf 127005875298467)) (lf 139100906021021) (lf 53332287348761) (lf 68727060930661))))))
set_option maxRecDepth 524288 in
private def p2314595 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x113a6ecc38106060f6c1964dd78b3e16ea4aac955003d37161f683811b8a241a5facbf5159937562ce8dd380ca16f26e8c78b1b9f12bc38e4dcd870e23426e5c411079d305e651871c926724cc60b4dc9899e174a6e3cad3194e16f26e2cae31b87251456688d09b83240c6b3cd6715bd36fe1f689069b7b01941974dbb8e3a36e65fa8a809b6f12bc6dac71d150616ea6d9c24d04a6190c31f80eb01e236c62878509181d36be64b871e945b2b5c5164409892614fc2604407881200842034dad923a36ac3388cac9b57244c6d4c67319f134762ca8d1c9b4f01440524da58726368e0fc8246995b100c6564da18a92151439a4d9f90b607f43b24d9d87260d726cdc66d19ae244c3378cac9b3315042934d6189be35826cbc54f004e19bc41c4d958a9612f26c9c8c309ba363c3b185ef10b621646c8c0a3006d363e00584dd0ec61da442d82029b1b2e7c3108b849b17152c2604d779aee1e543c38b189b13216c4514d878f1e2eda6bbcd77176136166be8d83906230aa6c0c6f90e7135fe6be882d185535f64898401185535ee1c18011018535e65c8861d16fd35de3c78b1e9aeb1dd43c78b1a9ae705240aa8476985719946154d718aea15a44514d4f9a9e275a69dc61f0bd5316e42d8c5a93bf277c69d88ce9adf04a467c4d6d85ea11ca6b5c38111a135a662588cc9acf250c56588cc9acb07c41b04d6399da2332513cab5144d358642c87629abf1fac39a4d5d8d9e03726adc8d51ab332645654d57852e009a6aacc990b81354e4a68a4f0ba5354648687349a9f2b844d94d4d95d629f2529cacf14a5352e0ef82229a932bac5274d4785b6089a6a2cc6f14f9350e0ae80dc93ff259c55389fe9a831bb43bc8d3f899e1d2269ec6fb117525de4bb8ad7132934ee4a58ad494c72b5c5314d3985d211c24b5ca6b128300bc4a0896a9a6f0f9c1dd4d358b1e1aea699ca8915d62882698c5a50d06190a697c1070ca5343668685c0948b29145708a6e9a5b342c5124d2b916216fa694c49109c5349e18083309a4b041c1eb4d23904e009a690c2231377252c4dd49b5959e26d268fcd1b120d347641388a499f320ac67c4d1b97e6276268ccbf3148d345e37287489a2b1b943a64ce188523382689c1f90ec9344653f89b29a1f0b1401b4d0d948e1af4685c94514e13426525890712922b9a683c7a511d134163cf88e89a07340450349f793ee0fd2680cae113ad33fe3bf88d299fb1a5c2f44cfb944629fe5708a7e99f320b40134cf7980e26c267acad3130f29dc4c34cf3917e31a2678c9e115d62812677cbe919db2514566498b95ae262a675cacd159e2822674c1590879339e18783fb07a133963ff877118d5338e17a847899c30c3c1af4cdf8b3a16fa66ec3e1120d26de4ed8223128f251c4db4cdb916627545758aba99b31a84291865299af20c40134cd58f46334e1d088ea99a313742f74ccf920e33365658ccb95c22b7a664c94315be241a663c8bf0c42331649288e8998718744774cc1867e301c4ea4cbf94fe1d2c65ec943151532ee35185ee997332c41964cb78a4a194a65ac94b13bd32ce1d082f5048d32be6578a449963275c657c94315962342656c401004d32ae5658ae113ae0cc2654c5bf194f25245254ca5923223b2651c5bf15072a0c55a8a4899430cc464fca4b193b29dc4ee4c9b944632665708a44992f30e44ed4c958e92324e6378ac89923312c4694c8f959a2b3c5584c8d899a1d22645ca27156a2b424d7cac7135d322648c8c87872e23aa4f7c94d13dd321663f89b899071e6c4744c8195a613fc63fc949145131f640d891298f713542e985650e9131e601784d7143b25945638a1c98ef1bb44594c758b4a1a3426a85d2989331244eb4c73924223a24e0c98f154e2702638c30307ce0cb2637caeb151131b6257872098d71b9438f4c698c3a17a2633c7390e6e1534414802698cb1ce439b854d0979318e2bc8c5498c309b43f44c5f8dce1fb43e44c5d83e61e8c3b44c5b90b200da62cc8530fd1315e45e88ba98ab0b2401b4c538a860a3c0134c5195d626c2627c25d07a5313637f88ba989729fc624cae11595311e0448087188131164f38c43956a2a3a620c1e503ce2fe65fc8004987f0cb461ec1af0e7530ee21683d09873251c5414c37810a0d0261ac8a9095e17d42dd4c3383be0cfa617cc2f149d30c64a189d7065d24de49b805f126a0012617c94d148530b639d87350f52072a606c005037e3032615c663004d30a61ff83fd004d309e18a8c25862e0032611c7e30fd20a6c610c543004d307e16281ac983b074c0d781ac92c7258c60dc01f12af24dc4ab4c19907e1d2a60bc9310009305638385250fcd304e02f8c1180ce303e0028c0d803e24c456b895498170cfc604cac9180f2bac4f04c058f0a1c7a601ca890e9120864118821004d300645c88b717cd2ffe3ff8bfd87da24125fdc51f09392fe6017893515b2258a5fbc963005d2fd64818bf3928a2b8a5f8cabb15d62b225f7c49509261f825f6c1f30ed12fae04d85ea97d31de44674be783f21da25f2c785119d2f8e1ba88d097c31de44664bdf8c02184c5c14bdd86de0e045944bdb97b62ecc5de877117952f6e5ed8bad0ef22ec25edc7730f0a2eea5eccb850bfa2e7a5ebcbd717b22db42fe8b7097b318242fb8b8297af2dec5c685f3174d) (ReplayFast.packedGroup 6 0x2acc55a8a729f03053423c4f7f999629427bec07b06853dee24487489ef3060c23b49ff93fe00ba49ac935000917b603d84c50bd93dde16e8957803e255c4e74a1b958e286a7bac2a505460cfa7b9c26b079d3dc61fd89129edf012c09080769edb067c0e74f6b834a068c1e74f6991ea240a56fcae115be24127b3c2bf07ad3d960f286f10e953d8e4228847005e27fc2114f6184da0f3a7afc8bf11dd3d760d782409dab0c5c76a4f5b828e047c0c44f5982ba1aea7abc17d020a056a7a6cf4d0e913d563d488ea9ea71ffc7a54e7990de2a2673c8a889ea3148424e4a8f956a20f4547874e9e9f16945b74f4d915a17627a5c871120a3d266658aae9e8f0f5c1e781231845348e0178961129d20d64148d22906720cc01288349e8b0b74017896113993d0e0fc835c9d4b1e247174c6983fe0d9221ccea51e7910de0aa815918d10d8e21c8031086d0d6e1b188b706b5344e4628d129e831dfc26788cd1c6a176a79fcae314e2241c08c86b69e7b021430185d89e7713842b58579113d3ce621a8c62997322ac65c4f3798920cb279ac6730ce2009a799c66d0cde009a798c6890d763cbe2aa85d29e5b008c01284049e57056421d4f298b1e20fc3bd87ef10dd3c9e2f98e2a9e4b1dcc4678c930e993c8e5a783e116c53c862a485969b6f1b946db4f1f86e23c761848413067d36d62cf86071b693c6e55e88b29e33071439b4efb83be3bec3a44f178c0e167c7164f158f4a1cf2789c8a5025e0a4c2024f1186060c045934f0f8a8e2282784c1bd1e123532786c1550bdd3c2e004800b1d9938f637286e7177137d66fa8e3d1c613446688822292c32b5c4b04f09992e0cb2783c4930a5135163a48d450e393c160958cf89e0722cc71e85d295472b5c5514f01805e022c4b38aa712f93bfe181832c950716ec54187209dfb01ec2ec4efb988a0cfa77cc771095e13e464d85ba9def23cc3fa89029deb0b6c43c4ef38ee21c72778c7ff095e3bbe4818d190b75291e5678a469ddb0c3c45d4e438f0e240c5f9871e95032b3c5404983959e260a514ce4314513bae4918d049dd31f7c3294ee5860236fc1b48ee49dcf14045718a25959e2892772cae313ca0d024f5ca1113d5386e004804f1c353b8e02981089dc321943b64edf9186002426e80a50bdd3b7637287ff1b9d3b6e41e87e29db312bc2e04ed7873e11c275ecae11d793b5602783d09da7133c768c5d30e923b3e6218a549d9b0c6445d4d05917a3412765c5fb1c9d3b2616d87ed1c293b1e0f987649d8b33344674ec383be00441114ec188220d7275fc79b0ec93af656f89029d7713142e94eb990ee3ade55a8ab29d6b17ec759c4cf1d63163c27c4eaf8f221834756c8cd1d5735642dd4c9d9d06174a525ca4b193a0cba754cacb11a53a9e3f68ea29d4b39141a04ea38dce1c7a750c79d0e690cee19d874e9d3f0d04623833e92cb25940174e9d899e176264acc9511993a6e3c88d671d2d3a663cc8734959b2b3446a4a7594ee29d274bc8f30fde240a74ac009020e386a749cccd12153a462928c15079a194a747c4b91d1b1cd43ac849c9d1716947184e8982da38c4743ce830d6d3a1647b83e7120d337647b8cdc9d0735245364e8183be0d0a628c8b30446314455d4e7f97ca1ffc5fa4e038dca380a73ec907037a39ee5748cb5065939e65758aac9cef0f642384e7597ea233a677ccef15c539ce1f686b7120e39c66658a6e9cdf0e7406e4e6d907e39ae37687489cb7184c3c88e5b1cd3163c30986b49c530c0419649d78fd6244a4a2c4c51c51250e5378a71128625144eb8a250662140c733c0571cc525264a48a749ccb026c69d4d0b8c2e342a731c49f0b9135360de8c6a93c335344f04e618c12233272fc7eb0e3939766378a42943b28740174e5b959a233272cc60917c1395e0b686b69cab01941984e5383be1d2a728c6071c9f163c35a4cbd83be22cc3a58cbd1579279656789e4951b2b3c5464e4d837a0cb464b8c6c929b22cc55d894d13aa29f419885b90e41392e30880651c9332bc2de4dc78c2201946e388d29c8f1c043f049499c2a252455b4e4594ae390e53b89e89c83034c06880549c7f001c004870a9c7b29445708abc9c77167426784af0ba630bc2dd4d0b871a05b446886b7159b342c5664e3987b2241a71bc2db044938d66a48ac89c671e5c4694e31810a175a527c085129a293c2eb4e259c4a0cba717c2db10e138b625785ba9c5716742dd4e29907a1d22713c39b1b4538966a489d49c470e6c1b04d698f1635a46364e218b3a16f270fcd690e3d3876625871e97e322cc5f888d29c3714a43294a0f99620cd24a5c94b141d3866184834097e72fcc5404e178b1e21ba70ac58f10f1384e3b988cc9c23133c3a64e0f867e083c2264e0d895a1c72705c4a3098e13fa704c5a71265381e0428e0588260d02701c1df0e9938062d085a3181d37fe60483409bfb1b9c3fb84b10e3937ee3cf891511d537e64f08aeb12fd37de47987f5120937d647d8309116537ce37387ed0f0a1c726f8c5d909de02fa6f7c16700c202f26f6c005135a24d656c893492c7258c0174deb8d021ada6f4c28104f6114a6f3c0850685300e267858f10de2ab45758c029bcb0c041a04de38fa21f2429985109bc3059420d84509bbf01841974cdf80ca337a6eeca89129a2b244664ddb87b6)) (q (ReplayFast.packedGroup 6 0xe142ce88d115962b245698c991a9229d42e990310d6940d61ed903385b62ad2818c4e90b75407e1d188ec92ef407c5ab428781d603bc5288a6f0d6a1adc0ae852f0aa605bc4bb8995132e175423a8479145a258460d848707b20b3428982510ff20a1a817c39d11d5407e80f902d91fa2e7280fcb7f203e2eda815c97b12c9407e5ce901f1649409e1888204a03f407c5c885f31755407e80b8b911756167c8138a5114de175c35a86b7026a407c1b5837d070625dc3218a5f148e38b24bbc13501d603c40b789770115407e0de859f20561ba43758e2d148629345088cb50c8618fc77f80eb01e214bc80f502b837a167c1818a13142a22cc52f8ca7196a190c31f8e21159e3bfc075852f00ca0f8c814c16f127e266a813c59f204b32647164a2f82de144c517899aa0470c0c64c8d01146e0cc477f86e90dd6019c02f83e312662554810c4b10b75407e1f18c0ea03b16942eb501b87020e145875019870a0dbc5854acf87b62b3a80bcbab17221a0c5ce501586120cfa809c25f0fc940462e4900f892217aa806c41307c21132805c26d1e8d2c5e46888cf17b21e3458b85fd162540262c6858712c5401e6668df6a00b02142ed500382a6042a800c38f0022089a7ffcbb70f1a2c927fec14d03113fee16182c703593fe60fe876c9fef09b47ce87e29feb3e743f04ff3806a15cc7f8c7e9158209ba7f7c8f711e62d3a7f6c5770ae612727f5cfe51fd32f243fa8bb69fcf2f245e78bc1107e1f1a7f2cbc91fc22eda7f1ce3d0fea1c727f0c6e70e3938ee71d8bc30fea2ec27efcb0917562c9430a8fdd8b1e00442804e03976e2c945e08e03167d3f6e352857b0d5200c40ab88670eb217aa7ecc57b10ce1a9e01886aa8d4b1a9c01986a49faf220444587e09fab23dc5ab4fcd8e0e22ea78dc157014d339e67386130c322bea673cba70c2a2c1262ecce718b93c2638187629c771fbc3ff8bae99cf339c5c1860515f5366e38387090019364e09685c895af197456b4d8f81420d7a673c5fd0c2e2bda634c493096a2b8262ecba7171a17fc5824aeb87ce23dc3ff8ad91a3624122e7c5cf06852b863f08ac110752aee0cf8aba95b71e4c4674ad9837a31c256bc64b0cc22b040134acf86060df4563c1bd06592b16209837108992b0e292849c95831f8414787e8957f05b41c4845295770a2c0e54ab58612104c1b881df067e2a9e678844c953b06ec6354a7b8d7229de559887894d31ddc7844a618e06364a52ec91f1b35296e3818d8e94af17d471d4a41918a31a251fc42919cd28ee45e8c5c94070adc7e6401f9406007a002ca03000900be534802e927b29a449e499d94d226724adcaa712b524fe553893e92772a9c49d4a2f954e28ba4e3cac7138d24e6563893893db2b1c4f649a7958e269a4bdcac712f525ce563897292a72b1c4a94a3995b22a724d2cad9134927ee56b89fa937b2b5c4de49ab95ae26aa509cacf142528de5708f1a946b2b8452e49f195c227c24e5caeb1395271657589c493232bac4c8496995d625a24afcaeb12bd28465758a5a808f284402349f5942227d24c4ca11131114ee53b853a932729dc4c9411d94ee0472519ca7714c1285e53b8a568acf2ad42b3448f956a123a4b7cab512dd0a1e55a828683372ad40cd48ff95b623fa459cac51165285656188b294272afc45949cb957622ca4e4cac111651bde53d86f68b5f29042d749c7947e16ba2b3ca3b0acd271651b8566934328e42b3453b946a14ea4cfca330a75123e50a848e9327285c24749919426123a15ac9cb056925be4e482b492db271c15a4287938a0a1a0cdc9a1033525a64cf819a823b264c08e496793220472023c96f008d257e4b68046805f25a4017495b92ce00ba00fc95f003d25664ac801e927f256c00f4005927e001249ec93d000924ee49d8004927324e40024c618e1231826d9c8fb1b653d063008f409c9b1e3c7264e438ffe390a747c7031d1d35163728d449b6f1dd46db4e8d8e063a3276ec77b1db9371e1c38dc69aff24746bf4f258dca3c927d1c6fb1f4537be1bf8dee9a8320fc6a04cd38f52334a634c31118d13f2e4628fca9e8723147a14d4d8eee35326cfc7051b3d35ae2fe8d6a99ab22f466a4c598e02316262ec70518b93db61458f6c886f22fc21b4fd392323dc2783c53f1e0d3f463d488ee9f9f1b9437786f1126300140e0893115ae268a7e6c28905f53f2e1878f429f931bec40e87369f8f05b41bf844e9f8b04bc33f8fc3804a103a7e0c5230fcd35be6b7847a98ef137c3b64abd95c22af463b4fbf902a244a7dec17f08f53eee2bd856d11453ee644e856f1149358e3c58d629f6f148c380885d0fc13ed6291857c9f670db461b4fb189221da254ccab515312b7e56f88d09f5f074c26287689f5b07241244fab8392009a6b0c8c31ac1276656789d89f53230c45d4a9595c22a527d3c2290ec93e9612e82ca9f4720743f0853f0e692b7e56f8aca9f43054c1e84f9f8b4a2db26b7cd6f12253e7640b8819004d3e6e13283ce92c325840174f99851e09c27cbc54b0e7539ae2678e6a9f2b1404281847f09653e4e1f989069f230acc158833e9f1f01841f9832e9f17309c7c54f8d833e0f3a7c5c10107a1257600f8a6912b93e262d285d29f0f22b438e4101820200327c2c7ef12093e0e36e88a48a9322742a488a29567) (ReplayFast.packedGroup 6 0x15c1f283e30dce424438f8a370e421fdc2d6849f12b2255449c85c912e6094c2f886b50d6e01a40cd858302c607544b04215842a2eaa50fc61f1433026c2f442159e260854143902d17a62f545ce8a5f0d0a1a1c5e48303164a0e14309879711a22b2c5688ad31a023adc5138a7521062f0484884b3179e1e6483d44b3964a1e5c309870d0b62172c2c7908b108625844a089951432287c26b908d09f20b6c25987f11c294246379908f8b5628da846c58f164a1c342d885cb09ae140427c80110966006c0b786bca1171e5c181838510ee21bc16b82d10fe2258450c89551f2a0f9410b832ca107310c18186ed146e16b42d5905f0e96212c4b2893904a606c40cd505f83ba07645fc4f13842a0a1c8168bd317562c945ea8b9d14be0e141818bc921062f043c086ed119e2b2c51b85ad0b56417c1c28781119e2b4c53a83b10c26396c5e78825122636b4789857f0d69417e5e98b25070a2f043c088cf15a629d45658d0119da1ed482f8dad16d5417e3098303070a16c41ed8dd920be0cbc0d8893312e201a4844c16b0d6d420e5928385210642163cb88cea1072b2c6808bab210a420c83dc6f9104a41ec39b8b6b210f06bc6ec50858f32420e72d8bcea103162435a507f82ba11da83ec1af0e6d41ee37c88251ac241dc45282f31e6941e639c87350532072a83bcda10b2d41d616d844ca0e7026c1af507187c641be0dc832c83db089c112819103d90856143821517a940de16d8abe842b187445f88e90f361e943b788ed042a1a042f284c517562c945e78bc114be163c5e486ed107e1d245488c6f18fe2ab47ef887707460b6c5b54a5f94be3cd210acbab042a187445f88e90f361e944768b25179e2f0430a8b09073a0e8c81acb3f206a2daa4a1c5ad0b5603bc5fc42158606187445f88ed06ce23a43cd87a50ede2eac5928bcf1782163c79a86b514be29c45398bc9151a3adc376883f0e9621dc1078215128536662c78bc294bf20c437d8913052e0a3439d87e30fce12e42ba8d98856b28b44aa4287850e0ad45ea901714be2f5c5e98bab164a2e4481b8b7ea0c70e144684db3948a16ea6a9cd531591297e80b902d17562e445bf8b9d0be61674181905b20d62f248318b9116fe16745d585f3178222f447488eb0c620d9c181839d07462cfc5b5841307b6297c52389d90b7641b477f4a5f93e6297c6d983b8a0db127c0d78d80a0d71bec40d89130e6a152c834c12f0ced419e49d897ca0cb080c37bc00b033a319215ac2870dee2f5480b902d17562c945c88b9d0bf60c0c2d2905b056a2f042b38bc920c71bb4830c4cf1e0537d602b85c88acf1bec40d873712260a5c79a42b58b4a0c0c82d856716d60df41ed86f9117a23a43158b0902da00446fa8bc920be260c4ec8a53142603046bd8eff0ba61bcc37a808300fe01840d781b9098a132c49a89330e721cdc4aa904d0ed22fdc24f87eb0a12162441e81d3082a0b3c128853b0569417e0b6905d94e21ada6fac81b0b861cd22b3c5a50882321c81f8b3f0ace2f043768df5161218ac8294567990e2cfc1b583030b4a1be445e83b3161200447188df5010a295452c86f30dea26244f580c1017e0d041a1816300b210740e98566a0b71e943cd8bcf1782133c82cc5d31a9229b476550578f4a1cda82ac2db06fa1132829c3a311e1321e4608c868acf24e43b2876912ca20f4262850d0b06159a827c57909c1413637c879b117a1d8a37bc28717aa1c3480b902d06062f4c5d58b2517222e741c285fd0b4a23445658ad115922b4c6808a371d6e352453a86e30ba6175c245904f07b6376419781af036200ec49e9053209a133c37b50538e6e1fac4128bcf0f26414616d8e14a09f2c941c28bab0bfa23445698a7516d636b4825504d8dda2f043cc904b9d962f3a823c6f90e690a1e1438bb6962f2304476497785a221da143c3b112ee0a1c5ea8b91205a411c5ce83030b4a272c5648bd3162e2c92824c8b906bd2c5e1c28b16a08f2eac3738bd3164a40fc5678c491ad50a1e80b8287172102d605880b50d6d0a1e1438b9ca08b01a449d897494671e7c475428794660a1a821c8c1203d28ce2fd8baa890f23044768397073a2bca143d02d17560a1c5ea85a50606410c4e58a1513923c0c53689d5142e28cc2eb8b25037a2b3c81f8f350c7e1adc3218db304ee14342438509026a03ac0788c1b12b224e45fb81d50335410e59286e70dd61ba41818411207e2b3c1be83db13aa34044f78a0707760ee422680f1059e0b5449c89bf04ad40f6460862b203f0e74476455581e2303a143cb25205a0a1c5ea83030b4a407c4e58a15146e284c7818a6d13aa285c51989e313e61ad435b8acf0bae190c31f85550a5e057409a8b6b01d603c4243903f1b660ee41ec83e308ea11dc4aa8367072e0b344b08933167e3e440ea896ca03f169437186e70ce640fc5e48f35159e20844ea891314220a3431f85050fcd0ece315901e850f0c0c2d2902d207a272c50a8a37139229b44ea8a1714662b3c2eb8b6b159e06f418185a50c8618fc35b83b306663bfc058836706d60a1a820c97312b140f65ea86e7207a3404567903f979240e45b5503d8dce1bac37485a5205a294453785d30bae050435a8555179240e45b58acf082a27545fb8a11126a010c321503b88262daa81cc6730ce220846568912a06f))) (q (q (ReplayFast.packedGroup 6 0x427e1ed8303117e40d4312901f11d22edc4768b3f159e27546808c07140e0cfc73381df213d431e14390c7220316745c850f3964a43445e9830321e617cc3058b91161243c480f90fb96d6104c59f50f3964a43445e9830321e62e442ce90fb1612019487e8b6b07b643e287fc9dd194e388287ecd850cca35f45db8821037a2f2419886e719b543ee59290d117a643cc5c8859d0606431c5b583db0826105420b8b3f11820e74475876f0e8a06f40d88bb70f4a416c3cd8bcf0d122f042c78965099e43dc377893900be43e65258e20a1ef28dc5118a8b0a0208443a6474587b60c0c77f89db13aa277461c8eb7128e272c653874521c22eda3a2c76f0f4a1e6c5e78bc105b6163c110874510ed431e5928d850cca35f45db87eb104206f48638bc90dce43d64e58a7d0e3d43ce18190f116d60f6c2098b3f203e2c24032816d065e27744c38d7aa03f22fc312901ea1e3361433282871afe35f45db8b09179e1fac41081bd00ca1e245e483310dce36ba877cc390e3d43461818639070a18244688acb15aa326468089f12046252c85c9071176e36145b583db1bb20cbc0d8805f21da434485d80f5077543b64c6898f1272129449f50d1870a18244688acb1a020c0c8118bb71b0a2dac1ed832f1bb206c483890b915a629d45688a27082a105c86d90d10b061ad2875c31121d30c4c00650d1835e18242ab8561185620c43cb821d09f2434451b50e7918e438c2f790e58d4200da871c4df006d4386257878f0b7622b463650df854e0ac411050db8c1223445658c9921b543762428a36a1b725844b28955094a436686b8938a047340453f8609060606f43c6909b2045435e2d1805f1c9112962d084a50b75383e5648ad5180e252c707502b86823e44815808ca1ab231c50c50d38b76434637190cf893e1cea10ed0970b6e162427d821d09f1433630488d0a19712bc39149c181ea270412b50c98dce2e22143c3a3117e0a1a863c70d1afe35da862c87110de0b4480450c38b421bcc50950c180ca3f1c681832ea17f1c2413187e2a17b16742eb50bb87b6059422750b986060f9485bc067065d42d61978115077542ce3e485330fa142ae37c8813215542c637d881f0e7542be0088502a15b1be4855c7990e6d42a6400858d10dd277e0de878d13be3bfa853c1bd0e4542960cd8bd52147197c5bf47439042244a0cdc19b175517b637786f117f114be4298762850f1894476419b8606066c143902d164a2f545bf8b9d0b3e14bc5e983850c1223445658ad115a632646808a35146e3adc53a8dd30b7a16ec84e86e300ce017c24285ed0d0a1a1c3a18bb7212a376477f83d918fa2f2437a893b1266266c4aa816f0a6a1af284ac49f035e06c439c873b126624e43b787eb103620944aa896517922f3c29a884310dd1d0e0de90228bdb121431f86b50a62154c4aa8a2d12661bd4289452f96fe167c5928303117e42545db90351612182c1c180651942374c29781af14862924526868113963adc5138989196a1b8c19783d907b62dac2f680111af602fc0ae86b300f61d0c39c8c65214312442f747438ede239c3cd87a50a0211ec5e08bcf0e860b3443b45ed961222fc59288e90ede1e945e780111fbe17b405f5035917e189447488ed0f361e941ce83a3178240d45e7452f8b3e0c0c3058ca11ba606c40dc8a43193228444e58a6f0c8618fc35a80eb01e212342978c0ea12b22fc18181bd212a2c2431288e911da0d9c1ce83a3167e2dac2098acf07b6275468089cb140e1b94226909f97820b6c3cf8bcea13b0e14838c30320e1426e19888ad0b6e1c8284cc3131175425e0d881b91c0142561c18ca180ca32846e95093893e42363cd8d80a11716842d1893289d7163c2754dd38c16374a0cdc19b175541ee2d689389e27203c00f8aa09d87083c80a4a9b918e2faa274c61d117e23a210ac1bd03a9066e10a8287205a2edc5928bd5173a0c0c0cd86810d0a1a1c274903f159e0df44ed89d513ba32d45138c43180e261c56a8ec317a6187445f8cf30bca01ec2628a9a9d873ffc46744e986062edc59281bd0dce13a45e9861d117e33cc47488ed0bca01ec3b78367098a07544c089e314462a2c54dc8ed06ce23a43b78b2515362cfc70183411a0a104c5e78b6b07663f7a54dc367072e0e745b58b090c2a00440b680c089d32edc3738303164a06f47ff8385119e2b2c5688a7f1a0207544a3871f065a187c3fb87f907ca2c244aa801120022584151822283370c0c5ea8b25176e0ec40cd8bd30c3a22fc47684e9207e110456783db13b627544ee8d011872310c53a8a071cce0b6c5e78d0515362f02733cabf158a2c241ce8b3e9537187445f88ed06ce23a43b781bd0e7e1b9453487b113961c8429c886b1b5616b42d5812f080a09dc1f1880f0e9a2a6c0ec893289d306f4181861d117e23a43b788ed06ce1b9c0ea8aaf14de13a45e0879f179e1fb42c7887905b62dac1d98b0909d7185435a44e9837a0c0c474876f11da0d9c37381d5136613a45438cb5159e2dac1cb83b3167e3b0c58444e9837a0c0c37381d5151629bc38f8721093e172402b833113aa28444e583e30e921d3442587bf03b21914424894287c713ac27486b483ab29fc68087211cce0cc20cdc303176e2c940de85b11ffe0e144678acb15a22b4c53f8d0114ea2b3c198832d207e) (ReplayFast.packedGroup 6 0x22ea8a9c24b077145460758642a29f1e54857514d802213fa8a5c16f2283256c4cd513784021db2891c1fb06b9439e090804b00e5425618183db1f8e0eec4f88a0698131e040ef88cf18124052605c8c7013617bc24b8571002e302c2715035898a1402605c09b072a03542318c0a9d1706c41984e8190361cea6efc30307ca377a683c303212932c600985009817231404d835f06b629041898201001a439c26e8cba953b0e144688c49217128be1c28cb092e3160c26585008913202c54e44878f02077c60588ce833714f42cb40b587c205b42274029833600a4592848716fe122459283e71d0a2b744f783b11faa0c0c7408b9d077603ac078848716fe2ba44a58ae714ea28445718ced144a27944ec8bab1dfe41c41978ad903622edc89e8bd3145e25c46838b3f016a0d024b8cb0900d240d44b88975172224cc49f85a50a0e18fa740cb25090e2dfc2448b25090e2dfc7428ae912962b9c53a8ae314a628944f289d9173a2eac18183e707623f54838832f15b2015c5db913f17a628bc7408b09226e341c59f841d083e185435a9009179e1e942748e8b1721341e460912316d62afc0b682db0d6e2f3c2f88d06a247230464383970f4a23b45e78ecb1af128be5928681202e40d445f861d09d217943b787a5098a452a243ce8515ce29d456e8a1115c6291c5ce8bab06060ec47ea91230b3e0dac1c2837d0706284c59f8bd31612450431f864301d603c40778a2f0be2121a517c48d0d6e1ad40b78553132a28bc37a8932a28b332c7424a2f8b761adc35a8535145d450680f90169e63026c463835e856b0ad428940299e622c945bf802909130dac1c28383167e2f4c81e8b0880533cc45928bab0c72066c2448029216b32d45748e84805344fc5e983b11faa42d418183e71dfe41c41978ad903622edc7428ae315ba2b9c57489e5144a27bc53a894b07760ee401e9141228a3f1c4ae912522522dac4e180290276095c1a086f3167e284c46083970b4e35e44765141807a2dfc58480690c56410c4b88b3f13160d0409d80f489133cc45bf8b25175618e4181819b07ce0ec47ea913f17a63a145718add15ce27644f28a2513de29d477f832f15b2015c5db8e811612451489b830313b20cbc5848059164a3bfc0d89071144a45044ae9129077a270c15582570de6284c2d38489172213a43b787a522973f7c5e7514580ae06bc5bf91450be235e400885890d7a05b40588b6b211a127c281876f0426321c8a4c343167d42368a48501099e42345e051498ede1e0c6c08bc0a28b172424f8615002216248a24e81964a18ac8218b3f002e104c5b583b3074622f406d8bc100f63a0227dc583099613ea8a3c1450d122fda8a2c5030ede1e0c88288e8a2871b943bb8720a28304f4892513f9d0a2b8c676913d8c2623426a7c1b920e209fc6a78226a277289c27c50b586060f9c85a51398c2e373285acf9315c62b744ec89ef216944de7c98d1b1f1d41068208068a26b2b9c53a86b6a26700ec2d485d6a2631e94643512f8b061aea58bc397162d44b64cd816ea257231c50f51299dfe41c4893c1b1181d44961819071065e24fc01e898f01e932c6658909c9e6318e4181819b07ce0ec47ea8bab164a3a145718add15ce291c52989ef14ea448c1b5838506fa0e0c5e98b6b16120a1c5c885f30b3a3c9c710911714261214033899d07760ee40cc8939131a03d434581330d6d26762f9899d028a04dc35b499d8be6388403391170b3a0c0c4ce82ab077a03d44c6898b12f62654045816f0bb240c435e499d884a28044ce802f02de3cc2891ce8515c633b44ec8a4706060f9c1d88fd5219a3bfc85c9071065e2b645e981b100be01945db8b09206a2e442ce8f2714261214890c9330956255288fc30315c62b744ec8a1313de0eec1dc81990f8a095c00c81b901ea017c199511d86062b8c56e89d913de44641dd511b80ce0cca50cc8c10c4a286288cc30321720cbc02f80f4a22f168c02f85bca22b310c4e451138dca3932888c5630ba5443e380910d917a1db2031c0630185442e6c18912a2131bac37489348337066c5d5502f918240ba0cdc19b17a9441e2d085a31269440e4ee8ca713b630e430590e0a1fb127c39c50f38df61cda878c6f9209a137463250d192c2259449c84a512a9431e0d1826ea1831a84852c42f006d1d164d98220833742940cd874511f62f2459288a720b62dac1be905b16d60f6c18183b120b616c47268bb718fa206c37d8f2d18560a3414b8c15213f12f439d505b8cca20846be474586062c948688bd30e8a0df41c18b6b218e2c223a2cb2521a22f4c18190f30e8a2c24032905b16d642561ed90c0a0b743c488090fc8e8b43cc59290d117a616c41818639218e2dac1ed909f172217cc2ce8745167e425485c90711dfe0cbc0d781b100be416c8818acf176d440e3718b3f076243dc39b881b1792440c3769105917a2f02881cf0b18c943de3d2879b179e40cc5e0505b87b60c0c50989cb13e6282452183bb2176416a84ac5f307b60c0c4ea89dd1a02301c4f78ca7140e0d0419f83bb2176113c226808703ae044c16a905ba1da03d23a2d09f172216742f983db060623041ce88eb0ede1d140de81b9176e1e9482d879b179e1a2c3448bc105b6163c267844d21ee282450586e30dde27645128eb721720cbc27c805f2129)) (q (ReplayFast.packedGroup 6 0x17ec04d8b908a6720442f88b2512322dac48a8bcf05b60df41ed8303065e3bfc02b81b10cbe40b45ce890d14f6281c5028a0d13e228d453a853302d603ac02d91510d720eec2d58587082a105c5fc453386fa0f6c77f81b106060cbc2d88a770a6529ee5928abf08a6399c584815d002e037a299c37d07b63bfc0d881af06060cbc16d8a111396190c31f86e301e2123439b912912761dbc2c6853312ea29ec53cc16d00d129de2d885ad0b5624ec4ba861500d12046592891916d624545e782db06fa0f6c40889d51a0235245038ac5157e114c7338b3f16120574460862b11de005c3cd80dd178201ec04d8b91099e176a408c5b1164a24645b58915179e0b6c1be83db121a197c8168b9d102205ac8448453145f252c53c481186fa41c416d83db102228bc5368a050d6a1adc22685870b1a059420a8962945f3bfc0d78303142218fc4e58643091a1b8c07891290e6e1634299876f14ee1ad2408c37d07b63bfc0d88303065e0b6c2d685ab225224ec2c689750d6a01a453c894b157d08768bb84f8811f2c945d58bd3070a023c5bf9085159629fc10e8bb71ffe06f481188a718d90ed635a81390d7908765ea8bab164a2f4c047908515a2289c56589f11a0232645bf8609153a2b241c283030052446434083b5123a20945b583db1bb245fc19781af161216dc5e488fb21a620940d785b7179223ec487891d16d60f6c5bf83030b3a167c5c88b9d1856204445a86fd0dfe003404a85ef098a0872408c73b0e6e225c14e8d950496124c1de80e10ca516de37d8f9723110ed65ea808f22321a043868bab164a2f4c8428ad314ea2b246038ad1144e3adc5658d0119322dfc3048a9d145e0e141818029125e2f3c2208793121a16dc45488fb205a16f46e385bb179230ac02b8b09093e1bec85881af157632e43f187e7076a20f4531895d153e2044862868b02862e441a08c0b167d16de3049117164a2f3c3c98385219e45f42db9120a2fb18241c2917ca19f1c345e486fb219e16dc2dd849f0e762aec3f1883d14c6257454f88111c2d298e2c6853910dd16de032859d0b3e16dc2c786bd027205bc4ca8a630d2a158427c518b8362425c845858d132a462a867c3310b8206bc8675121939616ec37a86f32241462e35e813902dd45f619885c10b7a12ac84b511997562c945e9908515a629d456589f11a0232645648b7f0c1200a48be891d104a2dac6ec81af0d6e1ad40b2911911f640b45e4866323114466181838507b60cbc02f8609153a28bc6ec81b121da06bc88c90d3a1a6272a88ccdd903620f6c3048a9d145e0e14181859f212e44642c083bb082a436a8c4c6fb0e761cdc440918597de12f28becbab164a2f4c5bf908515a629d4899ce51179d383e35a858d12aa422c499848b8de6272a159c6f31271023e5928bd3070a2f545d5830300520acc48e8b6b07b644f45658ad315aa34044c3894b1bb2122c340808f161241148958b3f0826383a047cb6b07b60c0c5928bd3070a0cbc6ec81b1175602bc30b816d1f8e2afc02c83af0822104c20b8217167e030403d90450b96231c047835f12f243ac23e8934a08b197c80b448b97562c945e9838517aa00a4159891d16d644f45658d010b62342c584865f208a40b45ce848b1721411630f8b2517a60e145b583db06060cbc02b913d15a629d400b86130d6e057406f80d701360ea2245c3db070a0c0c2fe8d6b0b4a2b2c56489cb1a0228d46a48dd9065e45442e981b12266122c82244b3898e45f2159cbd50566420c3408bd3164a0e145e78793119e2b24603830309662c2432f90170c3e44ac59f8341067e01ec0ef85e911862f02259cbab0cbe40b45ce86870965420e5e989dfa3062f3a4bec6fd0dfe0032212c65f17390ace5e98b25070a2f3c3c988cf1592301c5688a271d6e2b2c6808029125e11045ea8bab0606460c0a2908313be0cb41978bb7035e461424f86130b1e140c27c909d042e08442b08877056600bc4ad8a0112fa10941a185d1230f00ec0465185921a45be39e873b0df21ed284ec49f22dd420e5e98029125e2f3c8c181450d022c941c28793119e2b2c680909d15a629d42208bd517560f941da84b31612197c80b8b9d22561a1459f841d2012452c30986bc89672f4c5928385179e1e4c4678ad1144e251c5658d011756185c2598bb7037a197c5ce86850b1e400485782d1095a45c45fb4c798dca2f02259cbab17a6185c0578b25070a2f3c3c988cf15a2289c4a3865f202e2e742e5868509662f2440d86fb1e6a3f7c2c790af093e11fc8588735035e1ed4800873f05a231e2259cb25070a1e4c4678ad314ea2b445138eb7159634045d583032122420c25951839cb62eaa8c0c2a5044945068a081709d77167475d511f9996278a156c30315ba27bc1dc82ad07762b8c4ec802f12b62fdc4e1898f223e168c88380f50362446a8bfc3831b79346e68d832ea2fb169c2e9517b891a144a8bcce851ce21ad28bbcd491441341e1bf8d06a2eb16742e951738136189406e4e6f813618947374d4380f6350a8b8c3831bbe41c460d505587b641528b7c58f215d45b6262849ca2d7204c39a5169a19a459e6668e84a2cb1cec8b1cabb0fcd458655d8736a10b0e14842515f8b1e453a732c8c71cc945763cc86f9104a1cda8adc3db1f8d45662c587f110dd455e18891558e12) (ReplayFast.packedGroup 6 0x429a7efc6e71f2f1fb438e4f3f82fa11da761c0650b7d399e3a488ad0ba5353e45e879f11dd302e402890294f70c448914a1f85ae21e2506ca711e7e42044aa499d900e241235cc6b51ce2240a358c2a705620892357c3890a6705b422842ad8862429210dc6f103b21d2a108d1610fc5023e249853f097d00a601483b106062c940478fd507ce14cc5e9821106fa0e0c5b58b0912462f3c10d8bb7037a1e243ff890515c62a044ec90a70666127c02b82ad0aa712bc5bf42ad8c56172210dcb250a662f4c108837d16d6248c5e7836b07060d9c00b82ad16fe42d410d44fd897243aa156c7951756163c59f8b090a662f4c1f383b11faa181c742917915c62b9456e8ae7148e294c75b89ef14ea1af40ae813922e6405c5c886390d123884033899d22960ab44bb421b97560df45b58923179e0e0c584836b167e23041b3858f043617ec5c88a1f22e61a040ae8e851ce21ae210dc36b167e23041b38383161218ac477879b17821e545d5858f06fa2dac1f383031d0a45e45718681144a287c5068b9100ae133c199821b0a01085e87588ba84232c941088bb7216a2b62109c689225d084685a8b250a662f4c5d5821116fe181c7428ae714ea2b8c4f2830307ce2c948bf8b09217231c41d88fd504261a0410b8c0b16d6462c4918bce842f291c181832f00be42e42dd8a13090a12ac8944213964a31c40d88e8515c6291c85c907107ce0c0c197805f21da2ba44a58ae714ea0ec47ea9179153e084c0b28217089a10542c190d0842f2b745088ae3148e0b3c22390d1223a154c2cf863e84272dac491913284230f9c181832f00ae31c4592853317a62eac3588681042e17c435786150bf617247428b091722127c57188bf225633cc4f28a250bca2cfc03d84c50686084c10884fc842f1ac4592853317a60f9c18180170b620ec47ea89011756353c5b5892d0f4a085c3158d7916121a0c34586891f1e05b453d85891d0a383e73886bc94f745c48928bf7082a425210bcc7107ce0c0c1978057164a2eac2e48e85093e2b8c5748a25129629ec1678219042e13fc28185610d6616242278413082e2cfc5fb88c122e223bc1ce8b089a9f14cc5e98c71035e0f9c181832f00ae16c45d58923179e163c3ca8a0d0c5635e458480111d0a2b8c512909d211928365d585c91d0a2b8c5738a2514ea427435e8b0902ba0e8c06f46b1964a14cc5e98c7107ce0c0c1978057002e24045d586b116d624b43d28a0d0be218542fd8b0917223a147af8ae315d20e744f2894b167e29ec2098ec2941b2c942998bd307ce0c0c1979071175628343158b0902da2a7e89a8e84941b015c1f38b2517563a148bc8ae715d216242c18a751296422435b8a7b183605941678bf68d6314cc5e983e706060cbc02b8bab12462f3c2c786b10be218545848e850746037c573815d14ea1ae2358cbab0b1e45e2299cbab070a44fa047cb25175600a45ea808f123224545b58bcf07b60df416d85330d622edc0de8acf0f12276c6808eb7128e281c1138221158a2afc2298e67089a003c1578b3f161205740b586b322e621e45c888011006306c8a346b1975614cc3408b2512322dac48a8bcf05b60df41ed8303141a276c4ea89dd1a023adc6038d49194e281c5628abf08a6399c2268b3f161205740b581390d62105400b91730f2a385480b8b910d12451c4b2897b0cbe2dfc88b8c0b1e4e022c25585d9183613bc6a74a0d975614cc592891916d624545e782db06fa0f6c181832f1dfe015c50685f10d5e29ec50489e5144a2a7c3038b7e953f1a04592865f0b92405c24f88bf0bca33cc262807b0f2a13f47ef821122564522506cb2512322dac1be83db1dfe06c40d78303065e015c8388bab0a661a0448a8bcf141a2dfc85c917f00be2c2454f8a09140e291c4f28a2513e2302c7078f971792206c37d873711c643dc59f80170136189406d4f97948e0c0c197805f217223ec86191291eb312ac2dd4e0f975643b480b8b910c721a2c34480f51c1e2f2440d86fb0e6e1cec3b7879b093e3acc5e04e0f91f60eec20a90d0981716745c888bf0c4a28642f48b3f00f6381254fcb2505b6114c2268a7b02721acc20a862517221e54344914721a2306c49a8a490956131c89d4a0d8d022c9416d8bab0cbe405c45f861d0bca29ec2e484c51412127c512858f0f2a13e2299cb2512322dac48a8bcf05b60df41ed8533176e06f4567878913b6275468089471a92281c1138221158a2afc2298e67089a003c0e98b3f16120574208917306b62e4403d85fb14192a764a98958941b42f42eb8b7f102316942124533964a24645b58915179e0b6c1be83db0a662dfc40889db13aa340475b8d49140e2b1455f84531cce2cfc584815d002e181c2c7879510ee20f48b98b910b3a174c26284cf209a2f02408c53316fe181c592891916d60df41ed8eff035e0c0c19780570a662dfc8bf8b09122a2f3c16d88111792206c37d873711c2238c53d8017141a037c2c78a751eb12046592837d21720f6c181832f1dfe45fc5848811036206bc02f907111f62a745368e50953b383c4e58a710dda291c5e090930b7529de24f8d809023015c59282db06fa0f6c2ce90971722163431286b5145e29ea299cb2512322dac48a8bcf05b60df41ed88110be214cc6808a07158a2afc2298e67167e2c240ae801701ba)))) (q (q (q (ReplayFast.packedGroup 6 0x2f541ff849f11822cfc18088bd178222fc5c88367161202141a181df164a0e843a08b6aa3db2f5438b85dd16d53b0e2ce85f91d8547ae1f6890a8423123c5db8bd507fe127c4608b3f117a2f0445f8b9111ba22d41b384cf0bba2dac3a083a5164a077c3c182110e2e2a2a6f7c5f51c5508463a7874d107a1bb45e4881304211d061f684cf06022c2404286030a0e2dfc38b89e314a20d0c8d883410bb246bc80281e50b4a16a449a8b9d228e19545d5471787da332c48545dd917e2e4445e8bc1099e0ffc24f88c1167e0c041b383a307422c2459280850c06077c3c18011068628a427f45078b3a17e40328a4b0b7d123e5ea83ff093e230459f8301117a2f0445f8b9106ce1b9465f83a1074a2dac58483ed23d6123c19789db1872141c3ba871c8a0f2f541b388c1117a22fc5c883ff093e32fc1d08b6b167e0e94584808506020fb45e091eb091e0cbc4ea89dd130e35240df81b7099e180c79e8def0b5247b2247c1bf036e02141f686e506020194030805916fe141c57389e91522242c8d8834110121c5c20d8959183624e45fb85a709a61d242af8565091e29542ee4507810a1b9450b91ed12162b8c5728a8113ca1c741a191b106821d0420d85070a2a2eac32a8b9d11ea264e2d28a128a2b17fc34490048a0f285c042851512b6310453385a7091e17742ec85070bfe1a4228ac01f12b22554518893923a6169c26989e3132628dc47988f50a2947b650b86e50fea202400f895912aa28c449c85a709a617744c9855d23a614544f188f5146d47ae5ea8b6b07da2f04372849f06020d9c19689db18721dd439051e785be114a65fcbc10e1a2c940de8777228629f46378cbe87ff230459f8301117a2f0446e88d9116e22d41b383ff17aa47c41d283a3164a2dac0ef91eb07da0cb44ed89d5128e310c603833f0822104c5ab91e7176e1b9453487770fd61ffc110874b179e0b3441e889ca3cf1ce483c81c715760f3c1eb903b8246103a1ffc8c1167e0c0445e8bc1117e2e4446e88d9116a0d9c8f38b2503be47ac1ff8b5723da1fac81d91f5176e29a46a683db14fa2dac60383a3068647e60428b08a3eb20c463e910b104a3cd45e48b9d205a2f3c5bf86ed0b3e28dc3be883f15161d2a81dc7eb03be0c041ec832d14d227545db8c0719ae0cfc201903aa3db2c948f58bc1167e0c04489873507b22edc196877713b6310c65fc4cf1c050ffe45a88dd117a2f0445f8b9111b20ffc489873507fa2edc6158f331e6a405c52b8b7e87ff479c59288c1167e0c0445e8bc106ce1fac65f83d907fe29a466b8bb6997f479c45a88df11ba22f45e088bf1722236446088b723ea47b45bf8bb71b2636ac8fd8743179e32fc5e451e7917a2f044608b3f117e2e4446c88df116e0d9c1d083a523ce2daa8fac7eb0b3a2cfc1808bc1164a47b45db86e51a9a29f454289cb194e30d28f6c73919ae2aec09283d4a3d706bc0de91f4a3cf0c04584808523ce47e45ab91ff1302278c1a0841123d62dfc2fc91ed017a111419751ff9612479c64c8d01065e0f6448991fb16fe47f62fc8dd4a3f7172479a90e7051e0f528fcc30108260f6c8fbc341186330c44f151f58e722eda8f8c8df1612479c45f8b9111822cfc0428301117a2f041b38bd523e227548f68c0716fe0d0c1a085c91b26077c20890e7164a0e848f98b6b08262d5a8f9c8b707a20f5c146840ea3e3230459f830111ba22d41b38331065e06bc1f6873916d62edc1d091ef837a2c928f6c5f90b3a27546a48e9ca3d717248738f3523d30f4414683d6a3cf015c03285c916fd479618087710dca353453481df14fa0fb46378c070e960d0c8f1c33f02823d8a8f0c3e120653a9e4378c8f119d32fe41f87710dce0e941ce8b25167e3a9c0ef8cbea3bf0aa40ca8254a3bb0b6c3c98876a3b70fb41be81bd23a1476618a800c9d4b3a948ebca7f155d475637390cf1d4d474e1a091b1083625828e8ca8113b21c7c8e7c8af06594736257859f2397433c38e51c98a82009a8e3c6eb060a284a606c1b7181914be380852ea38b0fc44058904a3871bac1828a36a36b306c8da51c187ce46fe19791bd993e16f28ddc14f014946e638191b78e0a00328dac561236705145fb51b186820abc1a151af8b4e131c2ec51ad83f20e6c12251ab9f2622ac7c751a980b20c1c19751a787da0dfc4ec8a81066a0cb40308059115e0c1438f87211012202c2518c0ea263248c89851a597922f0460cc6ed18313fc645c8ff0a3471e3446751a1830a037a8cfc8530ec946765718e84a337186446851998bd615dc69451978c32180c5c651958af234a28c9c627162d464625d8e98a31f11dc36c88a4a31b0bcc23b518b8b3e190a8c4c04900e545f656588cea2e70bcc450517185c208828b0c61100ca37348a8cc49065d42f62fb90bca2931e4489fc601119944d62fb859d0bae44ce71a88d0a25f019405f5129924a0eca861c925162d24de86186f5126d44964fa8ae8a247329c50a4dbd86fe36f2890c5c90cce447624884bea2371e247534c83917a320a88cc6f512713a9e0de8ea6a1ef327c2df4a5d8cde2972849c66f212543b634f90d38d3a00da867cc391391431675b886ea14b06f41114cd7905e335a84ec13502e5425625584f8a1271d0c846c4011e654216113822305460b82838c30307ca446a811c4b11002) (ReplayFast.packedGroup 6 0x3f9471052f38a9a12fa862d0c515a14bc692088cca5df246481c52ed8a7e149a975c38d02da33aa974c27505394b9e145826ea5cb049c23b52e38252062279bc36f06023cdc46751b38aae46ca970c8c30ed9303625884a918194b7e38088530ecd4b762ec85610bad437e0ee90df0e95424e48f9092a5b70e4c2148fcaa5b306dc1828330a5af0e4c1ad52d5810a02f2969c8d31ab335642df52d180ca328a967c7ab11e1464e4929192a16b42d463852cd8e02217c90c52cba38a0fc465c52c98f1a2352963c14f014d328e3c784af194643da962c3e9037e0cd2961c4cf2583169434185d2a57f1a8c2f449ff93fe109a95ec3db060629a295dc3f300c20cd2936c205058e49b295cc47508e2225c49450f7837a43dc4578c6ca56f128c3748720a56b074c12252b38b26226a958c16d01794abe4548eaca55b24cc00984c909fd4aae6f888b11ba54aa62d286830bad4a9e48c88eaa35b1e8c8d652a58de224e2951c57b0fc11d863b085eea5430aec17d529f872a4a7604d8ce0a537026c3118cfca5330b14102529785b60fb47a552959996281a949c395030a11c2948c1d306c94a3e2d38bf8a51b23cc4835289855e4a22945c19703220cb2944c2a308993a0637d8e80a50f23cc55e528591ea241a941c9151a094a064908d04a4ff0b6c93ec58f10ed41be1f4906ea4f737b40f5527987d20cb413d844ca4ef00641f5845324420b7a93ac5fd07d605ac675527384d60f5a54eca9d002549c6503926f999636fa936c2bf0fc549ae13587e8a4d30b2421e526784e20f52932c30106d2106c0448340a24f06e489350b787d642da675c8d119d6113a6edc3690826376a931c7a311dd45861f69160a4c323e43768a149be30fb4032860b065e27744ec8ca715c616f44548dbe9bab16742fc80650a0e0cbc4ea89dd1a92261c6f84a4b80ca17e45258dd4a4bf23b447487a9074d49763ff890a9db3183c76c510380ca440a6fcc0bf1bf20d0a87bc1bd0f1e43da92dcd1b12094966101876ca4af20244815255807a03ca929c2bf04e126761f8899ca4a323444fcce350bb11c6650a88b3146e329c65a8acb0b7e0cc438c88d287eb0fd449f89f89adb24746b6524f8bee23428d0c62d234149361b79168a4971204288524993d60d0a8e0c59f2381491e04485d6a48b2b246038342a3ab1e248ea51c180ca4702921c6131d3549064e58ac8997b20fc3768cbca47f0af417c50bb882e42ea91ec38722c148ee2cf85bca4733dd443b52378bee388291ac4f70b8148ce29a8e2aa46348b4227922f822e3882916c11b1c4148ae2cf8dc6a45306dc883522785a63e4443852258d063b2a911c3e715bd48862c786bca43f07d4217835aa43b188c2f4521b837e0fa4196521984d61f8a388cccb1206326451b87110b75485e0b486bca42b1e340de8e1d9c3a233a909c15902a60f4a908c6e90dd624ca881c1bd22060cc287bc4af18da0cc445690f6a41f1894906c3a511d9482e01984e2a4131ba43758c0ea1ff01942fc90fe958b0b6c5625207942a285c79e5205899e39b2712c59d0bf201947128e30a40706f43c482db23a2282422652018292062a8ffc59d1b923a0c72851fb902a1f828faca450d6d47c625781bd150546162ba8652a19f3b2c5388a6f14a6332c2e9903b9152240a7f2d117037e06dc0338fa3896212a46074ecf93962b72751ca2f089d355e0a6818a9a67202c1f7890a997f06fc75148d9903e207401345dd83be1bbc1a180871271159e01180211071111e2ec8ecf0e990d166998500844b077c04284cf0f06004479e8a5514b2251c4c489eb044a03042238344888b133c30180111e7a45dc28043ff89a613545fc4211917a2f044608b3f117e2e4446e88d907fe127c108844516120e9459281df0ace32fc2ee8bb691bf244c39b812f1aad17765bf849f099e1e0c2ee874d0e9e1bb441e8bc91f46206c8c245dd8bea2a2c64c8e2a8acf2f0459f8b2503be127c180865f173a169465f8bb70ace2f2437688f9099e1e0c51b8a8b0e99111610883ff117a2f044608b3f117e2e4446e88d9116e0d9c2ee8b6b010a127c18088df1fca2dfc2ce85f900ca141c2df8a43149a301c4c48341088a02f27f2cbb70dca127c32f8b9d0b4a40ec5ab91ed122636ac3f58f35179e208c3b88bc91fca23e486751ed87fa3cd281dc413205a0d047e4c9eb1165237e042849f0602237c5bf856717921bb42678603102217645288a3711f2109246fc085060216742fc80650a0e16fc1ec83db1486244c5ab8c0719ae04941a0841107a1123e2cf8dd284230ffc46088bd178222fc5c888dd116a2f542478bb704221fac39b88df0bba2c240d7849f167e0c041b38b6b074e0fb40e48507065a2dfc4ea84bb1a92009c2678f3d0b4a2ad63308b9c91bf22d42478bb711ba08443f58737035e2f544608b3f060222f45e088b706ce0e941d18b2515762dac0ef83ed065a2754603833f0822104c5ab83d7079e1d0614b903a8423123c5db8bd511822cfc18088bd178222fc5c888dd11be22dc45a836704222f3c8f689b313c6281c5458aaf0e820e941d18b2516d6077c3be83ed05b60d0c19f91a5156a0884438822508a601ec0438089082210645ab81af036220f4422800f02ba3d1c39b8fc920162fdc06b828f126a009c23e806b80d600323a0d1ed13c6)) (q (ReplayFast.packedGroup 6 0x11aa12c0a106c9508e0e28ffaa84300c401a84e10012029a9f1c14f27c5507e13287e2a83b0b240ac80368b6716cc390541b924e4c824d5c9ab13450fbe1f782d9089950664aa89610602489aa0bc1850dc149565658ccb19b904fe323863f027e4952a0ac6e717e1504e179847aa823027c006540f82aa0152a06c7eb0afe226aa05c569033550262ce85f51de10246048800ca80f0a2417b540583ea3672a01c6210bc935162578d44a80308043b253ff852e0f3a60fc5250a3a03fc0838027183e00329fec699006d4fee1cb835ca7f33e1c51153f7895e133c6a2c7751a894fd62ce85f51b6d4fce2a08528a7e317cc34186b49c0b0da470253ef8b3a4fb67678902a7d72d2c0de8b0ca7d30da41be8b0aa7cf008433f53e596a21ffc5a553e3809e042205ac373082602d2758c787095e181c75853e1837a38a2779c6e51de54f7e2d081b718214f762048653024a152c33f53db91f24f6688a8e6ca7af182c0b691f51ba54f560fa835ca56301941bf92b0a7a704ac20753d187ae068c10253cf8b3a17cc78188b309aa134c4f58e9e843b17cc2ce8771099e12bc2c7821d1b9130c66188c36a79b0aec123538b82aa318a99bc1bd19414bfe1638036a3cb028c2f4510386564bfa818c8ad206143c63ff91e49b731dd46dc4cbd8efa32f27f1c775266d38961c19102844b180c11245178e0e145a6c7c3011c4932fe3cd90f090c71ee47f147f98ff232fa430c3131b1d1dae09080268ecf1dac3b3467990c200d443146758cea008c33c4db98dca36e299cc7872671480e1be92029ddf23cc77753238f0e4e2a87bc78f21ed488e47b9222844b0dc411245b7902616da28bc517264535063bf8d409ad318346b451c1860647028b0c38d22c148561c292149c4b0db47124c69892a31a298dc6e726354af61be92bc9be30dfc6f842138bf6084a837c37d20dd46464139190a0471e2481153a78c0e42024b8c5fb12e113ee2fd84faa12323e48484ff38af63fca800c7972001296e4618a5aa6e323dc9d344898eee1222902c77b2409373e3738dcea617216c9854ff98e0a3fe26c7c8c71b1d4c663849318a537231c94d521f8726487a863c2bf218d4cbe2b893708e571cac99752e7833e4b9a8ddc04f23754b1e02792c6a797072c39d53c9931229329e3cd011dfd32be65785baa78b0fb4714c3691c513ec67d884bca7870c5445d53c1991e23529dfc7fb12c54ef61c083ed197236fa9ddc0110712089a9dccabb079d4ede2c7877b107e39e490253b5800e01ca9d9c83f10dd26de00889b71ca94ec6309934ea75f00240844dc38c12370a9d6c8f707ce496a9d5c06506da0cba9d4c3ed1cf52fb62708beca74f0f9c48253a5850209f411053a3834a080a2e7c5cf1c614e861809249a4922a4a9cfc79b117a23ba9cec92320a54cde37293369fe3125c7f8539b834a082a9ccc5fd2551348e6918012a72f09b43f14f87993229fc7c3539583e20d729c9c00700ed38662098e18a723113c22982a505bd3e1e7c385baa71f0c041a1538d86022b8c4f28342a71712bc6dd53898dd6064438f4851955621429c3cded03d14d2e3c286e726954e160df827d06594e0e29c83f499ef0d0c67b82229f670c047d95381801201ca38dc78f00220e240b682db0b1e1aec5388a73136a289475b8227215e1c6c70a537f8c56353a9bec4b11d594dee29b86bca6f31b943a552ab86fe4aaa9bbc38b23454dd64018954a6e722fc45d5371892e138a4abc95705bd4dbe1f68301065d4db64638eeca6d70ac45fb4c69897231a29b4c4cf1e994d9e0a085d6a6cb16747565363873a23ba97bc2d325ed409e1af902706b54d863cd88eaa6bf0e4c7a151118aca44429aec96b0d21351e3ca80110712351a9adc7ff0f0a37029acc49f0e694d5e4818d5f893e357a9aacd1924754d4e0d78222a6a323dc1f089048aaf155c2b2886ea69f1e444664be78f3a2f9a9a6c99502e14d2e3f68e1ea69312642714ddd919a312c3904d418c0237746a05347820e0f529a2c7f50e3d034e0698078a68722e445a839306bd36ee3ff8dba9ddf1fbc7774ed38b3a3b4a9a0d295089d4cfe24a84c09b9f1e1c6e7533d9e522abc99dcccb1d2d4ce62c784af10de475c38e53378c0e36e62578db70e3a22a46dc5335892a12fa999c36b14d14c563bd9314a66329fc528532f892a4bca996cf6b04054cae02888ba9d170c14745532981be037402480ac8ed722d43b55327918a22ea992c721115e0cc2991c81d096e1f842bc849ca6430bd444e53038f3a4c0a98fc8c10f564c761cd88eaa6371fb43e345cf9162173a716c8a90c1a38b297fc8f31996326445485bb222e019c97f890aa5330d8494c835e80eb04b46ca800900e94c6613687e6955725045554c1f8e121f4c14c8c1f1e8d4c5e45b83d107ae04bc14680269ccf31bc6a48e66a62b180c7694dcf8fda373a989c54f025e009a83dc5ab20f54c463378f3319f24c3e1fe8912a61b167c3068bf0a6171e84984c1f70ec938364048e0ca60f420435a86b70b0604644b15305923a0bd445253038f4220ea980cd01199632641c08dbf07da47ac88b88ab11e632e495790b725ff0a0c606853925fb007c550880c8e271c4c8e752fb97ca312c6f952f986020da419f52f785b2258a965c1bf25954bd6097812507a547961b591e49fcb) (ReplayFast.packedGroup 6 0x2fcc9a85589976e2dfc5ea8bc11fd23f8c5d5558796fa51745c755859fd62f52ac1c545098555f637f87312af956061f68adeaaff10bc1a8892d11d955ee3f793709c7738ecabd8bb4aafb0c54162826784ce06b2abdcbc70fda2f32abccbb717922dac5e78b3f06ea4beaabbd54317a94dde592937716d555d680c88d4aae70b2416087e2aae32c945e98385164a2f045e98487167d55be7ea8bd4aadb249c450550daa1a2dfaab5cc3915a2233c5e9412182420422ab4c7a92ac9559e0148b549c232e447088bc0aacb00a45ab4d37860634daab1c8c70bc955866ac88cc824f036c06e812700ed557e376874aaabb2de42ce8b8aaa9355245c8555b968a16745a15559964a2f245ea8bb717222f0459f8b09099e218c0ef808506ee512c53e5557a032233aa9dcbd32a762f52aaacbd31d5a2dfa675cbd317aa2dac80d83ed19d5554e5e98ddd176d55465ea8bcf17562f245e08feb23ae3ca2aa7d0f1179d55365da8bbf16462cf4221c301088543c65928bb7178243c459f554b8e0a315aaa4cbab16fe47fc5e05547899e2eea71ece3d175e1bb45d6554597562dfc2f98b90aa7f54fc5c8554391e62f22aa0c2ef0f6954fe5d58f2716fd54f6177829caa7754eca9c88ccaa772b2c53f8feaaa732f7c5e95537919a2f4aa9ac6e71bb954ce5c68b85171637cc5c45531aa6254cc57a85ff16e154ce2f985f915f554c65c18b6d0c162bda59bcb39166e2cd47948b30aa5f278c56588cd16762c147d98b8caa5b151425e552b918617aaa94c0ff02560f52a93c6a3006d54962a787e0aa47009c28e8ff4aa4305540a783d6aa3f0b1421e551d829e013c056551b8fda1b9c8e55519899e167427c8c7f1429545e01180250819545606f8fd1002d544e0de837d0445505e4939416aa231dcc9bc8c93119d543e18b83d6aa1b18242fb8bab0d2e2e42a85c0370d463a52a84c41d083e2fdaa83ca95151554161f38b56aa070e1c67f55018df217ac2f48577269153fe0b186b702860302a7ec1dd29f7212c3a5517183b245c29ecc6ed27b153e63ff8e1ea9ef0ba4a7ac42f08f153ce2578a7f193237f49efcc6d222e17049ef85ba8b9f29444f185cea9e338ac2dd859f170153be2d286830bfa174a186c30d139553b604f85eea9d71be43ce94e9838a3192a73c79107160b6c9e054e59d6e289c4378d5f09f12a760b5816d1539538e280800f047d53864e682dca9bf03ac1dd53c18c264f0470a45558df21e743b240eb81d61552a6ec09500a9536e04983aea9b304dc8a04ea5a2361fb4752415382a60c3c1eb8d11051a09c2a6bc313006e0804a1254d587ce4dc4a69d1250775534604d94cf872a0d6aa66c3e71f09532e2e48d9300e553260d790b4a98f07d41ad54c5812e0d6aa61c4dd001953061f6844ea97f0e6400b80d6a97b10cca5dc435006d2f9e37c8be6a973028c2188364a96f13743b654b58726522aa59c42907a152c615d88a0a83b15eca0e406382ce018aa57c0a10bdd52b642f885d006d52ae451889b052a0bdaa54c5252861529e16d8f4aa94b0804a51d0e30bdd5286123824505220bea67ac38f0022235467a80bea93f2624574549d85220be2a4dc56b09c126ae00b80dc8dbf005c06d80d50dbe18ba154c85705d6227a13cc191055209e44d55499873e061406c5497834a068412154958ee60dbc46954938b3a3c0aa48c54f1232524423b847302520e8c013828f07a60f3c7ad8147062e196408554918a9e0a54013812525ea0f4415b831505f22054138548f874211cc23a82ef0252009a0d5c7e50fc206ac1375095a4664252a46c39519c127e62fb859d13f25172a45c1f9118a0d82a44c6111b99225e44b888b0539083e1f69289089a0cb493c820f135707ac4d581c0a90f279450986ef1d3d52162268d030659520e45f861d0bc93e6e1fe8f9aa9035204579837515dd52061c6837b165151fe47d88f9168d36ce2578db327e11abe16d86ae99b72b3c3728cdaa09f1d948278768a8fb09a401b54598dda5162a3dc6ed28b551e60ff81f10f6951de1fc83f7004d51d62848962983b307419f531192364c42a39c10b004e05441fe8261079d51c642a8857006d51bea378b190f022eb2a37c7730f1a2c6a920c59d2482493aa36c5a10b463102a35c3cf07a2099407f8026a8d31dcc0df8c6b050a0cb2a33c6e50ee61c72a32c8150fc9518e330865d004d518630f85c8a8bf0e045f4545d8bee233274ec6011d39516e181838128b349045f453458dce4d12a2bc297039d515600a823ea0e70e64839545386fe46a2a28c93518360c14837544f9e6a20daa26c60d269d512e6378c07285622bc1a154498dc2151c2cc544790421f8a9c5c8c506c21da49c58764a88b1a0472854439e9221baa20c12527c53e8602480a49a2305647d049f79a22450a221c36b03be1ddc37281bd0e4229f45438c6f180e26ec65a93790e9a0cfc1a190df04420cb41988563028209f4221811b12c227daa1fc8b711721da4784943d858e080aa1dc667287319ac01354378bf63722a1acbd511ea2e72a19c8a71c3b1e1470e54318fce1f84161826ea85f02a40ad542d8fc21f9438482c104dd416e48c905aa4c722f4931542b83be1e0c3a652cf8742248c96754298ae2125c29354278a3a03a632d802680bb22f43d18764808f306c49a805d01d2))) (q (q (ReplayFast.packedGroup 6 0x55401b562184da00329b9c3ad08f52fae61583fd22150f1e1e383bf05390d5e2a583570e4e1cc45f595731e924dcc3d4909f2beb1954ab255e79182085a7a4c00b2bce3d229b9cbeb06ae1c9cab98d950caa4dcc0ac8ad70af6439435555a996fe2f4caf78b90aa6f192c3f0857b10cd54be2e18d94a6e72fac1ab87272ae610443b78d950b8e170c32f946326e60d8cb00843f02aa052cab2879d0f4e0bbc27188671252179c3f19539051a11ec1cf95f52a5d4dceab9876f2aca1e9c9b98fc12b5254e4a9b8acb2beb2d5c66595cd9d0a2f52243c379090d3d2600485252be92fae1ab849f1e922fac25c95cd0f4a5884ab486592c35588e48c8d84ac431a5cab4561f964a45fc58455d197562dfc5b593d7161157361ab8f492b9a5744aed81590f4e5594af0c6990d861b04a588036aba30d5c7a481590d021cc43508697006e151416082bb2ba230ac14e890f2962420aae8cf490d2e0d5cab287a72b9557361ab8beb097212447a48727093e1dbc3cc879d2af6453432c9610aaf7056446186a11a1e00dc164876ca99b2e0c5c48b87267a2e2a5f5c3571b2a1954ab48d950cbe0d5c32a876f17d654e45e99565119a1e9cae84bebab9a365432a865f0b860d5c7a4876f0d42138cabd95e1118e2faca6655cd9b2a197c1ab87990f3a45341ab8f4902b2230c3508d0f006e0b24ae6561d96fa16745c74f499e92002424995f4ac372f545bf95c917922e445e78eef8b3a3bbab0cc90717a958565bd8b8d0bea2dec5a98bc5171a2ef42ce8e2b0dda0c0c891560795c633b4a9b4f4986ae365432a96152ad2197c32a85c30cc21dbcb0b96191e92580427196072bb158060199600ac333d24a6690d52bb153367a48ce72999585e32a879d2ac958566ca83570caa55ee3d395649e932f145e88ba7177a2f2cabd8f491e51584e5e38b8f177e48145e6561197ae2f4c0148b432ab63ab2adccdf32b71116e22d845d0dc158365bf95f78c2217dc57b54cd9be65332af5c57d006d56966ad8e2aa02756cc329435786ae57dc0ac864b202655ac5f7957f8af600daab5c54b097d4dce019803121820c4438490bf2bd622ea7e0c263006e1c247e050c182aa0544006831300a9302602a800c88af2d5459e8bbf17a2302459143578a9644743b795ff0caa197ca3195f702b2115c1ab86ab006a15b42bd843b087e5824460849f266a22ec1aa95a486af115cafb81592bfe197c2e186550a96447435088bf0bd600dc1ab957f117e4cd478584be86af57dc35081590a964474aff85c308ae22fc2f5803705760b2468786550a8a518c32f9609266a4dcc1ab836288af57fc32f956f0caa127c3b7958d2a761dbc24f95ff0cbe57dc32a854b02b21a84687960f17a638f42a2960d28c600dc86082c9058245cc22b8897035e55aab07d11d18b64cd4970560d887624aca58c2c9296157de2a5808f2bee12fab05c1f90ed958264919172ac0f3e5cab185e71e0e0554b00c035087d3e5e2f393e30ca52f6671d96011f2e2b2c4668bd90e3a30e45728903175217f45c74f979c763e5ab02c03302a2580e7838652ac032ecc5e88dbb179557fe2a584c2abfb246458b55fb92320a1a9b2cb7326ca2ecaafcca851872329c56888cd16f638ac5c655f7801257d6af68652abe70c24920558dab1a2f52af8cb7d171e2f44af7c59d0bee3ab2ac6ce3b2b1a240a7cbca7f1996240c7cb55ed824a054408455eb8eae219aaf4c375119d579e0ac8ff3006d57962918036aad72edcad8956b0e41404e16490132859578e5e988cd15963264a9f55e1aba2577aabdcb53178a2f44abd8bcaabbf2f4caeed5b1119d576e5e995d997922f3c5e08d41172145365e98b5717aa2c94adf8b91070a18049114c8197a62c945e08b911612133ca81801119012ee658e8bb91712453458055d797922f545e78bc1267a2eaa77dc36b1df557565ab8bc916fe2f3c5928bc117222cfc181958ea9ab0c0ca6a55d38bde179431291baaba32b2c66595cf96ae2f54adf9370ab9b1c9c3ce876d0922138434b9564ab972f545e48bd3179e490c5d554cd97aa533446655c9ab862dfa29fc53f092612f2a66cacb19962d5c5e494cd179d571e8918e2aab8b406c46755c196fe5704ae1c5f5172157065e48bcf17222f04267859d0dda20fc768514d899e4532adfcbc90fde2f3aadecb5b16c248145b255bb86060f6c1dd55b996fe2d5c5e48b6b17222f045e9830307021bb492055b781ae0d4406f516196fe2d5c5b58b0917a60c0c8b044b5893e1dbc355800d0af615dc2b684b5092a009c92c959522e65542adad3fd093e54ea9b9c69725c215149b9892b11421eb2ad9c493001933ee67d90aeab630dbc59f55af8b2600daad6c049001956ae4918b16ab53231c2f485e5006e028426c800cab4f028400655a58eda5542ad1c49109c1568602780a6ab3f2f4c4668acb14fe5612901c3ed240515162a28596a4b31e8c45e9258ab3b041c006559b83be3062acccbdd16760da45b34dff96fe2eac5e98b3f1cc20c046ff559797922f3cac28b91178229f46379204ab2b235c45d5593976e2dfc5e48bd5179e1b9c9915493899e524aac8c91d114137ce5ab88fb179104865db8bc9179e37cc5e9404b80960482ac7c59d197956365718a812b093e5e5da8bc71f2e2f32abfc031006a55fc2f086aaab17) (ReplayFast.packedGroup 6 0x25c01b4f23920e240c79187ef16a233745b2545d96265174588567d8b12306ab3dcbd317922f045928b3f17221bb41bc8601099e595c469566d96ae2f245e08b25167e440418481df0dda59b44e45533913211e28cbd1972a6559e62bb84e29917233464590aeacef1fbc4385675809e0032b39c029169159c687d8b56acdf2f4c5e48bc1119a1bb4568966d98863842b35cb5717aa2dacadf9350a20344045bf49c7938e2592b34c85f006d08ee95c823b08ed599e172829ca547148c951566587022daab31d47900193b8e0918ee2acc31c9c45d565f89923102b2ecb491d662d32a3dc8fb28f509fe43b827f10dd0ef6b068b8d16f617e458242ab877a0eec1558256acb70fb45a05659a8a22fdab2bcad1188650aab2ac3a901a9594e267942a9e070c24781565196ea2db4a1b8b70a5cb04ac97240fd81fa0032b27c0652ac159362398477073e3d6ab25d64b16553fe601b8ff9001945468a888ceac97104c5ac56498fc20b0c3f3564786de0e1c57741ef84be07bc00656458fca00d413741ef83de06b2b21cb8f16fa337c5835641838606b2b1fc03110cd58ee7428b50ac6f040c006560f893e1dbc3d753fd8d364ff2acfd5ad0bd551f6384947d0fc5563638482630fcd536e1b2835d29b60032723c08f0f66214c723406f80de0032aa9c933141954ce3008af69b17231c2f54bd9893e1dbc25a47af976e2f245ea958517e63bda25acbd31756184cacf44578caa362a1dfcb5517a22c8c59e8b6906f2104c22b43578ede10442a58357077e1ebc24984952a66581425a873109721e943cd87a92a822f64010958d006e10f47e9867f0d32194c1e49552888b2eec58f8b8b167255742228b02ab1b5504208876f05760f1caa94bd99856009c32d95d6896b0d5c3d79533093e1dbcaff865f2b1a0efc3d7800b0f560734aff946306ae0efc3d784952a8254ccb02849309221954b07843d05e6439432f8661001600241e384b517b1583e3d582bb2c6e5654b1a83c6abc31a642be47af877e0d5c2a583c30f5e55ac39387310f36427cb159462ab6f10cc01b557f9a5e00323d7c54b077e0f0c1ab84110ede1ebc393879b0f5255046139553917622fc77dcbc1179e2cfc5c88bc9164a1bb4267883f06023bea872d0e52905550618788c111751ebe2a583bf0786127c3b7957f09810f0e3d284be877f0d5c3d784932aa61cc41df8c2b0cb20ff488583c3125e118414e83cb0ca6420e3409082a03358ec5e943c38f5e0d5ca9996052aa61cc41df8c2b07fa58f401b86650cb212e424884930012127c3b787a71afe2f6400b843d03161a843178bd300ee406cadb8c80877f1ebcaa984b90e620d5ca999605092a1244249854b093e5784ae5865b004e583caa08eef0786232445d83c9077e194cb1e93fc87870024056865b004e1dbc3ce8017078658f401b843d0d3258fc32986d107960a7422c81272c750f0e1e190190d7e194ab1fc6990ca615f41e48757117558f616082bb0539406632d83c30ca601dc80c86c501ae3202777cb7b178a2f2c5c68bd10bea3bbab1dd0191901550634b865307960f0c1e4829d11760aec46195410879583e24a95f726da576aafcc7ef16c95786aa9873106ae1ebca9996050922124c2a595f90cb6009caf08bd98ca60f2c1e1829d11322f62afcd5530f32152c1ab87af2a6612e43d3800b082219fc01080ff025e55c4933c433061e499aaa9c3570f5e54cc24f876f2aa657fcabfc65f2b1954ce24a84930fce55cc5f783cb26cb194c0ac957e9fbf2dfcafc953326ca57bc5e28fdf179556d646185e4aaa71ebc24a849306ae57fca31957d0f5e57fca31865f092a124c1ab849f0ede5814b0787b305e258ec21584292aa656d44648653079222eaaa9d46307ee10ac32a8bd31c7a439432983cb053a06bc5d586132aa558eeaff87af093e0d5c32a865f2c0a12543b7963b26da54eab07d5ff0cbe127c1ab87af0caa581424a800b0a961dbc3d095f72c7610ac101960f2a7558ee4959637087957de1879326aafb09943f34c8196fe2e44afb95a497b3225c14e94b1110a57aa3d7c3570a96365432a865f28c61ebc5ec956b0e4e1e74b1595ca97b31e9c25f47af9b2a197c32a835719022f64215842d0f5e1c9c3da96392afa54e4b18cbc9179e2f4c74d8bd48f5f0d5c5ec8d95085a10ac640865f093e1dbc3d7958d2afb3edc01b4bd999023654a31865f0caa54bc1ab854b17b258c439387310f6a58e4abe8265259a1f8c17e8757078e34f2abed57d087a58160ac9604aafb00d4018957d0d563a540065639918658cab18c54b06ae3654a31952f0caa197c640849f0ede44743d796312a76099438087e30eae58ce61388baa19343245c25631ac624b34ac6d5772b192f661878bd90e4e22ec46287b497b30c3c219849f0ede44743d79631118a22ec37187012aee2f62640c357082255ac3cc8c812c0710a4ab8cb3f060255c2640cd950cbe0d5c2e3956b0e621e64393865528c61984a97849f0ede24acb1b920b190210f44648033020a0564b199602990354e400b8435031656dc640520ba6da58c4905843cac6f00d42a294b0ac6b0c540e6563384ca22ec3f18885078d58c6b18843d02aa05642f35631886a4394ab1562fab3a0f52b16c261001958aeab982652c531f8c3f3852310cd589e2168036ac4b)) (q (ReplayFast.packedGroup 6 0x5b1e25c94630a960984b75959d262d5b163cd84c2984b1e942614bd9851a1f9a22bcc2508ae1a8c350869709822f64326864b0a960d5c26187270f361ea401b96912dd230ac6279564988b2f045928bc916d62cfc5ab959b188a3c7a612c65f0982115c325854b093e1dbc612911d266a5b12ac9c3832169420ea3b83d2984b518c26088bf0c9a0d5cb3084b9184a5a3275ccb8b16da2e0c5898b5b1ca2163c16d8eb914e5115e2a584570cbe420c2614d7d923235f2841c4570cb230acb6384950d4e197c5ec84c10d021dbc3cd95372b81115e2a595930986564c24f876f0f5e115ca3196c70982420c3d18017092a171c2e1959317b21a041ab8c1525460a3414486ab02ae053406b9551179e2eac5c88bb716d62c9458485fb0e35554623b88e308e1420e22b94632b262f6424f876f1fb2420caa856c78c9a0d5cb6850838c962fbc3f282652d19115eac9864b093e1dbc22b849521064ff2ac9cbd90982192c2a587270f365b1c7ec86a70fc25bdc25e96e52b255bde32683570972518cb68d6ef2d195b1e260879b0e4e2f6432586810ede195434c96912b815b1635190e5210759243d74bd989821e942a584c30cbe127c3b787af09821e942a584c30caa518c3d583c3182a0994ab244c189822f6432c9082ad3b0b0c15f92e0a29b0afcb634bd997b2152c26184c10f4e0d5c3268c2b229a549c62795e38cb25592627c3fd189d45365ec8e39893e1dbcad444c1abc638e4ae595e3093e1dbc3d78e39229a578c260952717b212543b787a70f32559414f936d17a655dc340950d17aa555c5658ccb120e240c1428ad314ea2eacab886b7026e4c1a8a6cbd91c722f5cb4e4e39abc6127c3b787af0d2e2f6471c95e30d025b14b68879d22995b463b795c0ad8b38e4af1869717b2130432d869b0d021dbcb6295c0ac1f23247664e399c72578cb074e39a7fa1b0c360854b0cb6009c17388a110b60b0caf195770d2e2f64340849f0ede1cc414e95f12da22b7471c56f597e64d128edd1db15c52f6626086550cbe12e45ec95e389821254325849f0ede59249fe95272dea578a640cc8117a5578e5eb95e2adeb130432584952c92549c9518037029a4ff460a83570ede518c32f953904ca0a3414496f512525bcab7ac4c10c961254b2493fd254600dc32f8c1528c60a2414682652a4e54e40a683570ede3f5cb79c4772c0f2f54b03945c89830d5c260968c984b5bb461244c18a96193498b96f32dd61302b79c64d2de3518cb77d6ed184a47a2b76c31504c20f5ab75cc272cc1595eb2b88cc9e4755bc7915593aad255bcac955278d42549aadec57b10c92d8eade8b62add31e6caeb56e7aaee564ab72d5772dca0c3c46096612b255b9624a849100164964aeb56e39fc2429c58e56e18e6212dcb33d4772cce009ab6fc2ed08ed5b761e2963505395b6e5b98b8529262eb2b6cc8b7079d5b5e17a839308e15b5646696bf2da7184c5b856d19a922e445e091012b9237226f3cb2b1bce2bd289bc8c5226d218e5ab8bd510c60f845b556cf85da00da527cb3f149e2c22b66c1bd16215b2e1f68e4cad9302149c756c785720a72b62c4950e6212e425b95f7004e55dc5e98bd52b965434ad895bf0d322b7c01b83d907da599c5b556c387ee599e12e9666ad8307d416556bf8c1a2332b5ec59d1b915aee433879b011d5ae63f383cd11755ade98c86512d353d8618a8f60ad6b309c1e8569b862a5a6ab4bc2bd10cd218e5db8bc910c62f52b47cb910c0259baa3cc5452d2d469618a876f04c25aa41e781d328f20f641fb968f2b32233c5e78ad118864692b47cb3b178a2f2cb478bd0ad6704141eb4e478f42391ab58c00d2d5f0c5c45d56ad8d3600dab55c36b0022021467b476d8aee15ec3b64267862a1c1413381fd006d1d6e3ad800d2d5309840d656a786022ce488d8b0aad4b2edc5928443167d584e5e08b2517222cfc5b5822516113976b098e5d2c8532f65e78b25167e0c0465e56a386024f62b50c1bd16455a7e15989649f0b0fb47c2569d893e1dbcaf1569b84da0f5ab4cd2cd006d218e4318bf31bed5a5e01b82671ff60ae4450569587b25a4eabb8bd517822f3c5928b6b294f2f24adf883f294d099e1338036ad231f84b248866ad1f23cc7c28ae3151a33b460c8bbd2bd22d82353c0350d4d5a36759956aad1708041ae503396ae2f045e78b2516d640cc59f4eb39d663654b44c6552ad1598e5ea91e196ae2f045e78b2516d6478459f558f977e2f345918bc7171e2df4ac78b3cacbb43fc1f3917eac77447c66e56178b3a17cc5414eb39d66197c6ca4eb3aad63accb0b8d949d6755ac75987a72bea3652ae6cccb28b954be7ea89069d672f4ca978357093e1dbc6ca87b50cc2171ca31865512523accae682ef2c760f645ea876f1faa241c5718ced119a233c67383672bbe53444309662ac7708ec239839f03123ff40198d7309c6179aae6d689119a233c67383672b32026c86a8d5701b13acea9c88cd15962b446658a271d663f54483963b2cba57345a256899596332c5ea945d9faa5a0292ad25528b95a1e5a195ef16895176467838b28b95a165ac95ef16b53c7e0ef8f1ead03241c1f38dbf168159761f3965c9fdf0f641469681120e20f43f18fee9d672efc5c78bcd1d662ea2b41c3e72cb55a0648388a711ee2d3469f8b44acff) (ReplayFast.packedGroup 6 0x19fc0198031028e5a4413a82fd124a51244738475052611e217ec2fd080e0a7272ec8db11ae51222dbc689188d0efe2228eb300120efc332849308ae194c0848031006630ac00587310e4e08242a58fef1cba16dcb4895b88b6f08241df84451d6639742a587270e62002c2498c2b0012199422b8653021200cc0188fef2b7216dc60a828d122539762a587270e621114759800b09260efc61580090cca115c3298109006600c47f7814727c6038432c8491041217bc7cb88c70be218dc03b8e5c9fdf35fc65687b52d220bbc9744e5d9e221dbc5dc87a72d2224bc48983d917a637cc4668acb13e22d5cb3883ba9773005cb2a48858cb61b54369918d004d0efe2228eb30926115c3298009024a042401984910e4e0efcb4895db024a4f8c2f385f12c610efe2228eb30926115c3298009024a04240a382090a96009c248800b0e621c9c1ab849f0ede1e9c5dc85b717de3054442828d08ee397409293e30bde231c1df90b328b92ee632981250212051c01880330a9619fc013849f1be609d44348bb91cba249c1798479053a0d9cb0a960f072a0ef44698acb15a232646658c431fde590a72ed5f117a65a1c92a96849773152c092867f004e4f8c2f385ef0da61b4431188c722e645841df4b8997962de4aae8eac90c70a242394545abc22e22222c5450e621c9c10484570a960d5c24f88630f52427c00b853f092255043298125020a009cabe84450cb235f41fe818b2216235c47088e32ba64ca43e8d1012c251116092800900ee19e401380170ede19fc809951d0fa251dcb3380370afa15fc36886d901ae554422282cd1cba2ee4adf887897732ac45578a2519963a5c5c48b770bea2ee23e8d5770cf2002c103800900ee500c2be803704ba0b2c14983cf05fe1f44ac75403802e1b4436c80d70fa239765be8e5d0bea2e3a3e8d5770fa22b8c5468b6307da5a4a809c8bf2805218e2a287310e4e082422b854b10c630ac332865907fa442c49796670a7e12f42cd957d092219e4329857d020a00da431c4570a960d5c431802701fe04bc1e88315062e404aaacc52500193b1632796e890c708242a580210cfe1514393845706ae127c3b7853f097a1ed4abe86792dd255dc082955910c63bbcaf896850fa20e04762486386ae115c104854b004219fc29f84bd0a8a1ed4393957d0cf25ba4082955926da218aaacc4910042152ca3b96e105de00dc2be86d7112f1b6423b486397aa55dc3b790b30fa3241c4818bc907da57e22a2c7a50e62082422b854b0a7e12f42488653024a0414013854507fa442c44a88812d8e225a2a2c2090a9614fc22b84bd0ca6049433f8727004e55f4abb81050922002c3d3873106ae127c3b786390a8a4db41038863107a22145ea90b3120e0f6414e87d1178142ce5718ced2bbd1f46859827708fa092c12e87d10aa200da859cc4315a2577a3e8cbd32aae2b2c64c8ccb152a241c5e486ed2abe42cc3e88511145a3e9430685c1023625527d2cb1103be2caa431c653020a218c6408fa5006d2ef649382f328ee11dc23981850759151610487270a7e152c22b84bd0ca60494013957d0f4e21ac3988357093e1dbcaf885452ab220f4b4a95eb177a57bc5ba5695971a406cb4a55ebabd62a2c6218c9915a257146f78b7aad2b2e345b68b5b119e1834b26d301159557ae73595e1978a57bc5bb5559aaee08242a584570ca6049433f8027020a12443b78863190200dc12e96f7053932062c995e090c7226417395ea8a8b152c33f8027093e1dbc49382f328ee11dc239818506ce3202104c4570412151432f8661093e1dbc431968d0012124c24a8653021200ccb488e3d2aee2f545e78dbb176d218e104865f06ae127c3b787af28c659341328c148413082432a85450cbe518c33084570a960d5c3b787270e621ea425c859b2d1a3f5cb7481070c9e0414aac8863001a599c12e83152d2a0f3aaacc8bf001a0c54b3048638cf21394af545458412115c2a587a5223a520c1e180090f564cd404786550cbe518c2e386610b860d5c24f876f0ca65b94aac8109006600c42a288692c12218aaacc0172a820414a8e96eb0316035caac56eb92460bcca3b847708e60e8c7ad56e584121e94047854b0f564cd432a94632afa5592b03c6e51a7d4696376874c841308243d682090cbe518c22b83570e4e1cc425c968d1fae4694ace96e89faf5b94abe42098cbe518c33085c308ae152c24f876f1fae082488e85e5116a581c24994791f2d5b1e12e95eaac0f3f5c22b85c30a96082488e85e5116a197ca318357093e1dbcb4693170c9e51e6abe87ae84133f5c32a865f28c6170c22b854b06ae1c9c39887a709725a349b696070ca6041c08296eb116e003413081ad2da20824495803528f1581e327932f262e17927ebc65f2d8e1954a31849f0ede3f5cb7687af2a721254249957d2c0d5bb632f96c706ae127c3b7968d2c9a1ebab74c6532dda47a418b95b2ac9b518c13296e911721c24b16d59d23d13f5e32f96c70caa518c22b8357093e1dbcb168493092a194c3d987af05e630547eb828d2c9958b6a31854b06ae5a34a3b8c2707a20f3c083962cad8f197ca31854b06ae1dbc39387310f4e12e4b4696c72da25ba4abb8bd52dd622dc1e796f787b2241c57196ef99da57145e956e9a8c61f9cb72c64f2ddd5b4617994770539))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f04a7e800d00722dac1eb91e90496494c0ec8b3f2ae2077ca15841b2abe158c2648bf88eb73524083861316d60e2c5e086530cc630ac32f852904ee0ff48f4963d16fe00cc2a892a3082210f4125875b03b22e4488084cf0bb249d46e4814321b5494e1eb925329b5225617e83570e762f045e486ed112a071c61548958ede0bf49888d7f17a61e9c1ab873b2b8a2b246a48ad118862eac3099665164a2f0455d81cb052e442c951865f112a22040068b7f21ae4a4c7f692b8a5274a4c20894bd2ae14ae623e85510a3e15f426284d90e9a2e44880905f0d163722951c317268d4a4e0e5829705222aec1e78445061e041495c42fd86ae0bf4a0186fb28f24a8c94954798df60c5498c826d28f2147429187e3038e009c43380ff2ae65a6a949d53b25260032951d2a32aab192cb485293862e041c98386532c5655cc28e8523004e4a4c01b553b8a4a12743f094cf8af25a42a3cd31904da06b429187e3058e219aa01c2fd17a64ffe5ea933b97922f045e7883f0dda56fc99d84f18ede2a2c5578acb0e9221bc27888cca7cf2f2499d8bcea6e7518c0748eb2a67f13147365307820e47a41e8865328c603a409792e98a8219fa95cc207059600da17ec3570f4e0bf437d8969229a00dc08292b92d36111439d52b9882210d4ab84445957611140e5529382aa04b402a5219a5ea19fa8a6c85724313dceab98f7281d3195c0744ceb8c46505a4e3d3ff039525a629188550fc10bf63d38b2517a62f245e082fd0d0255dc3b7914d138e59ec5c8968f12d2133c7a081d3119a01ec5648d491cce12cc6e488490b52417c09a808302822c246758f678852533a4e3c5b117821bb45ea8b2517a618e42e586970d421a8c5d580370c260a7c4668acb15a22b246218c071ece2cfc0ef942b2abe158c4e34f67861e231c9b684330dfa1bfc00681071ece50928a6cbd317821a043b7950d119a2b246a4914d24ab2e448808dc8a29b2f043b78b250dda2f4ca8688cd15a2310ca7e8ad314ea2b2c6658bd50d021a5c35086a3175600dc48389030d6e0f643fe815d260e04dc0b2816316d62c2421592b9072a55c2859c42b2dbd25a632a8bde910b0fc448342fdaaee1e9c1ab876f12d20bf45e98bab17aa184c4668acb199642ccb3d830f1b7e241c5b583d9085222141e888bb020e25f2859cbc1164a2f243768bd3119a2b4462194fd1592301c56585b10c72172c3ad8b3f285613344e3c4c917822c9459f81df17a60de4ab88301271e4a1c0a08045138d1d6e9b686fd0dfe1d6c80cc8c7295e25f27f7d1e928c53e5e4b089cd05c1391e5eb8bc116fe2f4cb3d8b252cde2e448808429070a074c26792511b8e01eca678b0892d3391c22082fd2aee1e9c1d8876f17822dfc5e48bd317562c945ea86ed1d6639841c28acb15a22b2486b8ccb1886301c7c98907120653f41ec82850ff6306c4ac895513fa3e5c1878429079e092c0ec893921161284aaa41d983620c140ec89689f2f2f4c5928385178255c459f84230602077c0a083429ddf147c01b4ec5804a4f9a759c60d2da5391e17e876f10d62dfc5e98bab17aa2dac71cc6072c9a23325dec49d00192e264be88ba8dbf1044ab84457852e103a17ec6570cb6009c3d383570dbe51dc22b888505f9116e2c9845a85fb0bf4208960285fb0bcc4939477177a11dc187929302fa47a41e795a104c20a2c17e8364910b22d445b88c90e7610a49dc44578f4e0d5c22b86570cb6009c3d388850bca4cbc329810712fa4db445d83c91779221632b865b004e0bcc4939477110a1b54311842926e5115e32b94770cb6009c45a88b7118e1cec0e38abb177a0f5421581070c9e003422b849c8dbf1b7c5ea475ba65e55fa36fc76f0f4e55dcb778ae3081111b6329810704c20974006845789b20f32222c29707a510266df8b6a86af08241ab854b2d8a102432a87a32ac910261048357117a152cb62879b266a023c22b86530cbe127c3b796b90f5d0f3601b81050ca50d5e1ab865f0a96130c1ab865f0cb208241e6968d0922199422b84930ca64f8c00481090a8a127c3b7879d2c210f361ab865f0a96130c1ab8c2b07fa197c32c86650412115c2a5849f0ede1c9c39887990f3a442cafb859b0a7e12f4497865300121244b708105006e01dc2be883d0eae59841e6829d059a11b4204951d0dbe4062204d5b50be22f4caba8ad11d6e0efe5d5927d179d0d5e10484570a960d5c3b78445223a0efcb4680090926194c09293e30212009c0a3854508123054723828d051238e432a89292a725bca204c54b223a124c329812527c600240848545093e1dbc26186552a750efe22b83570812518c76284090412115c2229463093e194c08383bf092a46da204c4450a961022222c45706ae1114a3184b92d1a3b14222820909725a3439394630e62115c329810723b21d6cb30444584121e643ce872708ae152c24f876f0a7e12f400484910ca6049433f844527c60424ad48545918632ea222c0270ca657dcabe8105088a57c477795571596332c2a28e9716f218345c44445ab6a188c76f4275a202272a104c54b041209d4261440988ae4f7432d802708124cfc24f83bf8ede51e213ac2750cb21114ab483be880f22fc2f742fda29a081213ac54b08ae082439884451d66124c1df8c250f52002c004872706ae194c0928109004e) (ReplayFast.packedGroup 6 0x228441e88570fb6544498381d32ddb0034b54c3152d515bae32781072dcb563400656e197a62dfc5ea83d92dbe241aabfd3192afd5b7e3b79665119e51f65658c991c5934be71c8ae301ca34ba288c2550f921f3c42485109a5f2f545b58bd30ede51f466e8d2f16ad38e65e9876f1c715b4e3068b7ea8fb2f545e9876f2a863fa4481929395c638e66769665119d34be5ea886b2d8e2eac697881928c638e2697d6c710d6516c949947d2da600342918d2ea5270414b6f946304ca4a4ab6fcbab17aa38e671c8b7ea5d3194c09692e8ada751f401b800d04d64a8ab63c65b01d23e74b47826528b6215442b92a3006e003408296c5862a0f52b4ac4af0f5d5a3e132945b217e580ab46c721192e38a2b43d09b15155a1616083d0acf70c0c4e55417982a0bd41cf941708f159be12e83ce8b6706f41c2832d2136276c4ea8acb1872272c2d988d2accf51dc2158476a82f188c94d94172c02220c27187e3116a179284dca7f1a02426c51b5661aa0601946aacd55159538fe71f96aeacbf184c46656558b122544ab1564d9856192c326963d87fa0994abe88b907a958c61929560a45329fc51b92290e4158a646383932c2b4e54430800cac230f6c1c0844cac1f0c0c5a25603a54600329cac31127294a76463929cabf319847fa55f1899e1402af5c30f08525786a3b946aab8b07d401b55b99c1a22b47ac55a9864a16fa5f9c7f917e64712a6ec06d29b956862578a7f19324f7aac7c5c10b76019c700547d8e1225a4a3e8036a953002c38394a8aaeb12bc5ac547d90ae51f27fac7070a4a12744a28ff4aae3070c131829caac7004c2815557873e061423d550b8e0e1494560540f969a33745b05307862e4c1ca078036a8b71c1c2928969229a0f329ffc0ff0ca54f8e0838317260e33641eb937b8d4609ac01b500b8e120c54805529fa6323d8428e9476a45b0c5c9834e5f918e4a7a6c2c06d00192f860148b4a95872b4c53a8acb14fe05b430b937b0d7a14d4a3348958e0e2b0a104c76f093e397c1044725a45a241a278c4b110121c720a3c147023e061a20fc1bd26890bf66658ef68477183430c8af481cb08ec95c841f1b0a247c07286fb10360bf439d88952ac9039611d841f1afe2f3c5e08bc9107e361448f8bab08822f4c3b784f116ae37ccab28303041a184c2c788cd15962b4456989f11d6e310c53a9159077e09fc7368c19099a0a8c16e89cd139e258460d83e501ca057c1dd81450d7513c65e9823b083e35fc5e78bc1179220fc6c2891f17561dbc17e87eb19ae03fc51f95b10b1e3a9a20fcbd3178208ec95c8b6b0e4a2f3c20f86fb10360bf439d8b57035e517c6248dd8883f2f841068bc117921bb43928bcf16d62f4c3b7966528be2b2c5688ac915aa34044f88c43180e252c7368c19099213349f18b571be63764a2d830307b606448a89289008224d44d68bf703d2107c27853e38476360c17e4be18f6a1c9611d87a7104a196417e956489e30c24add8e050276010c620423b97aa08ec5ab8725179e2f4c5e084f1172218048b38be089e308ec3928bc117a613c49ff8bd525721dbca858ae319da4f8c466550b918e1bec5ab92b926e21faca9d8216a7ff1c945ea823b16ae2f4c95c876f27fe1bec5e995b12bbe30f456544f197921bb45e7883f17aa56fcae78ccb09e1536e329812511b152ce37e86ff2b4d51e6049800ca8071bbc3a441fba4da500c0fd9628a7c717c437d88c727c622ec34b831106260034759953b1b26236261ecd0119964dc463887eb187932c64a98cb086771804267833b26d14f8e2f888c72ac643542f4932f19ce194c32d93e2a677250451e933aa68f050c9a35403834649b29b9c3e706060ee22eec6f10bb946060ee9180871f18041c780110106234c5648ad31a92261c2ed93478272030299dc4ff0a0214d42c852b98e5e0822392c76f04761e9c5e98b5717aa2c9436fc38522ce233a11dc76f05fa1c9446c823b0fd61b7a929d4771c8d1b7e07f812f1c8e2f4cb32925284770bf439288d9103e207436f823aa5270f548ecd2a323b108ee5e987eb0ede4a4ca3b823a9bff10ac01b423b8f6a04443b781290cc203a49b98b7f1252233411d8acb15921044216842b1932332c6038bc117aa2cfcad88bcf175600dc48591171bfe0c0419f8e5b0aa20fc40a181e703ca4342949c7eb2b32494a93acdc91721494e4678acb19962f548f58b6a9faf153c41b488b87ee0a3c1e7472597a62f5499d86df85fa1c943b788130f4e20a441388351116223c36f8fd69c8f0c3ca5946dfa8ee518c07486df26da391a36fc6df08e611dc0bf83ac9faf1dbc3f5957717a6406c4678acb17aa2dac6658bfc8eb73dfc6df45638792147c32942fd86ae0bf42b186fb0e762fac3ad953b18561becb158fd68eb71bec3d388810e532aec3f1456385fa1dbc2b1875b11721bf437f8729001a041c01c8bc917822f3c41f8bd30dda198c61586590cbe0ff48f48bab16fe576488584112c7a5134a85892f1cb62b442a88a3f18862cfcad88dff18321d240a1965e8eb70bf41ab873b0eb622560e48c2a8eb71ed42b1c2fd0ede1e9c6bf9311112a1b8c45a88b90dfa1bfc3948bab164a2f245e08bd316d60e2c30988d515a2310ca7e8ac91a920034083875b0d02158c20881592ae210cc01b86a10cbe49522b1cb251792)) (q (ReplayFast.packedGroup 6 0x5d1607287a5176e2dfc25786e517aa2d5c3d58b250ede2eac18183e7037a3894726961716120dac5c88a19167d5d0e0ea8a8aacbb0c0cb2e517fa1fe45fa821c62d2085481e1849206ae83285c50a56ab96222cac7d296cd2d562bd2a99c9210f56005c1d181850c5a0374370932902aa54cab9fc303037a272c53e8c6cae7b06740065735ae6a17a2b9dc7ab2ac95cce679973329055ce600480a4ae6f22fc3108cfd2e6b1794b99d32f288112c6ab7966c89530a4414b8476808f0c24372859d139222cc8e58c43096212a43a4874b1eca13540f38c47008e2fda6adc5f71ab648dab98d11528555106a208652ae5f02141bb8342ae5b1bbc49c572b8b7a5bae03396eaa3ef021c02f91f6a9a70c2447b83e126a2104ca694f5385a6211c7a957299062071c39d572796b23954579572596922d0c5a092b115e15c8e2ba8528ae4316745c2571f974a2de45b292b11605270601980090a3e042432941238246009a099c44d089e0a8409989c0ae3b15e42ba8bbcae371bb447d4e1b809e59ec70d57199d8a536ab8bc28b1829536e29294db29515c560e490b0ae271bbc378893507fe451c2e957118cc2518c46c90b105161f8ab87c52315815c362918ae08817308c146840aae17052c0aa80dcae0b5574b828b38aa4b1474a92570985de11c2a6ac8f729a95c1e5be91fd171d25a637d8968acf71504329537391ee4dca999c30907ce4cca7f1c5a90d163102186cf9d12d1064e37288f7120e2b8c54084f115ba27bc5238607095e31b47f185bb0b82202c45885a107760ee408a8193061923ee47d967aae0b0c2451b4fef8c9a3fba19cc74d0672272ab81cbad16e65af45c25701873e11e2774c1071dd24a8ab7fc7090fc606a445d56fd8fc622e41eb56fb812a0032b7cc3d907f60cbcb7bc30316ad5bce6218eb7108e4de41518870876b211c43683b517ed5bbe1329615182a0032b75c05f18195b86400958eadbf04d40b856d5916242dab63c6e52d8d5b463328820ad8f31ac606871cad2b185c3088b70acab22c472a561584ca4a8aafcc6631852244aae3cc2b121a0bbc23955a1857e068c105558582ae1aaa104c297052608fa072c0e504121eb2aa9c00d29e7041c9f18cd929bb10b46ff549598820d0aa1bc107062e5372956c7ff0c1239848b3d35b29f22b2c4548c99199616f4195890a9c734a6c2fb8b909c3f231cb0a45b386de379225ac26d03590a0e38481ac841308246bf82090cbe2daca79820d041216cc34080e5176e2f043728bd30ede2dfca8684af0cb22eac6b48e6115962b445698a7f144e29d46e89089274e0a0c4aa895912a606dc845956100be019495642098b6603945db8bc10dca2f4c3b78bd529e638e45d58613119a2b2c53f8ccb0412459c25a8a0d9d0a2d5a25acbd3176e2f043728bd51756184c4668acb1932332ca4a8b7f159235245688c4319da1a0425a8b911c2250dc7a084b30b52074c454807b238a283449981e5167e14461c9842906b512d61d88bb717aa1b945e98bab0c2623345658a7f1c1a2b446218a95199633b434086390d421a8c01b829f0856554caa18fe9179212d48e28e1f094628340db89bd145a1442aa9d5f910ae4f8c805800ca92b184c2578d691c5a241c19585c0a2cf1dbc5ea8bd31c722eac30988cd1596332c5b5916719ba2d5aa0bc04100d1459e3b7886b01ca2edc2d9868129e638e45e98bab0c2623345658bd517821b945b5916712562b246a48ad1188634046658ced2cca0fb4965941717223844a1b84b3251622a42d49552a82f0fb46fb8bc90d421a8c01b82eb10ae09aca0b945b8cc23e72a0bc8a103361f928b3cbd31756184c5ea930116fd38e62d9868117a62f043b78697172238e432a8b7e9c731804b5e8e352d7d34be6218e028b6734bc6bf8bd30ede2f5471c8b570b662eac3099167119916ce32a85b2861b0c344aa45b396fe38e45ab8bd51faa34bc0728bb717821b945e9876f07ce0c0c2d98b250c1a12bcb308b0928b6505c8b396d4a82f0bd45db8bc10ede249c07481852aae0a3414d929b282e2cfcac28c4b2929516e5bf8b912202571a186d08b061a24ca7fac387161138e65ea8d2f01ca2f4c3b78e3916fe1954a31865d17563fd4aa18fe912062b8c676965e9feb0fdc40c826528b64a8cb6896eb001a070cb1a83d49c732f5469780e5176e2f4c3b78e3907b20fdc0748bab1cc22b2c64c8ccb1c5a241a71ccbd51a5e03945db8bc10dca2f4c3b78e39175639845658ad114fe332c62182091dee2f24ad095b10852391c7b08125020e3fd400655a1976e1dbc5e98e611596332c3728a7f09e2182496595a0a9e703943d95229a8b6003271ccbb72d8e5a52697c0e5176e2f043728d2f1c722f4c32f8c2b0cb248a271ccd2f1c720ff46154e399a5e196471c80e5176e2f043728bd30cbe30ac914c27717561dbc5bf8e6115a2289c5658d01193218245ab8b6b2cca0f6c1819117159e376485c96df247a30340db92292caa563a71ccd2f1c7253cab47c307127153ce5e480e5176e2f043728bd30ede197c615865916fe09dc5d58e610c1253cc5654e39902a30acb478881122534be0728bb717822f5471c8ae31a5e0f64a9783d917a65b84a318297052659945e9876f17aa37dc5e494631032516c0128655120e24ac455915100ae5bac32985230b2e) (ReplayFast.packedGroup 6 0x3f545b58bb7167e440466e86e506123b3a0c9cbb70eea2dacb3883e1032512c60558c8709620d9c1d083a32b162eacb1f88bf2c8912c605584b105ea5a4eb4496f30cfd5a262a79688896302ac47588bf2d26321c25896ff9aea2edab49c0ab2aca0bd41d096932de704bcb4bc12908f55a4e7ce867f2d13151c452564591d217c4b22565d87ce3932b22c029169651063ba9440ac7f3c44b1f80292ab64fac6508af0ac7f00a45a1423f9ede0352055c0ab0cbe08fab00cb4516da2e0c5ad8d0715ed50b647680d50c6108fe055865901ca55a411f50ff81424a62556ce67155a21da11fc0ab0cb250b405580e521fe22fcab287ab2e6a17c447388e10c4a005411f95f5abea2f3a11fcc2b0cc635f465682ef0532571c11f955d88f658040a58d0e9c4b2c947128b08a2ff2f048bf8bcea85b02ac32c80e5285a557446080ab21fe2864b9a85f111c20624afacbb72bc72dfc5b58bab161212bcacbc58f00ca05b4686418998561994331839b1afa32b417795c708f610c40c450ff976e557487f8bc0ab1700a45a6555d81ca50b43d58bcea90f448c2dd54418dca00a45a18b0d27d62d2457884af1c4a22c4541542dabc602aa9eccb25220247c2947c4af150545fe5db90ffaa8a2e448808b7f2e7e2eaa874c7ed1a872dfc99c8baa815702ac5e04aa780be482253dc36b07062bba0fdcaa725f102ae0fd80e52e6e0394ab480aa83f70394055968917aa039405587a9002e57d4ab281fb14f6218cb314a7b9e222d5c5bf8a7b1721218e492862d030a0e8ca248033265107eeafa80e501561ea4ab292b903f61ea4ab28b7f179e2e44b7b8b570b3a1ea400b876f07ce29ecb498b252b922dac316839d0df6133c1be82db187a281c52884531a8617620fdc0e50f5224948218863072e23047ea92b90ede2dfc5c8859d2dee29ec5868af1099e019487f838322fe4f6419883d9169e06bc0fd90b111b2060c23a847b085e0be253dc3e72c3e43fc584486396a22e2c5bc8b1f2cba2c0a0fdc6fb0e7654ec0fd8abb0fce1f8c2918867085e29ec874835c8e17445469f40ab81ca02acb99870a8b9b1734a43470b97aa1c2cafa8b5701561dbc32a8bb71e223f543728bcf0ffe2e445d58b3f26e2133c2fd8ae314a62a345098d3f1c22169c2d48845188e310434585da8e172edc07280ab0caa57d43d88b571faa08343b786e50e160f9c496903d179e1ffc9b88b9117562dac5848ae315ce2ba41818f5302da0dfc8d389d9142629d44a58213217606dca29928e8e171b945ab8fd50ede11048c9946304ee2f3c3ff8dbb1d0a2e445d584a315c62b941818e430b1e284c75b96f3036e21e42d48935139e0b7210bcbb7179e5d346a28b7e8157085c32b84c30155085e9ee80aa84133f545db86e50ffe2dfc88084af239507be5bf86e5264502aeafa80e5015655bc71d821703de3c44b9b820917a90d56acb8bb6841338f488093ec83df085cafa8e3b1c7a55bc07287b12e6e08245bf8bd516ae0c0c5ab93ed03de5c82104c39b1182196c074892505de410c58b80150daa53dc23d8479041210c41aa81f1006e22ec4e0870a842f57d4aeb40ab81ca5d1c10b94412e6e218c1d09747042e510407480e52e6e218c17789250cb65d3c05588b50e1223b431686d5002a11ec23c82091e7f0b141054863976e1b94a16443f8c5a036436d88ec83df1b94ac5955d27d90696019963e8157196c072973701d257d449282ef034a22dc21f85230c9e39740be8185006e02ac03c8055001a070c0f7443f8cb6195c0748653087e218c14d8f3e834b03a41778925117623b431686d5002a11ec23c829b041255cc0d2820aa9db2494239544181ca57d47629745107622fcb9a85f111ce2384312969729da5104997840700f62f547888b5728ba2b8c4c189e52e3e562c5998e0516bd51063849441080e4d242bc9644a9db20eca548709001a22fcb9a86252dfe148c997854129da009c9718037025e0ba423d56ff917e5cd431294410ca6101c0928f5b26921034b008474ad2f22fcb9a8625002a20eca5488bb034a0034a1880511a6f4cbc20341a583520684b7f81a50fce15d4b4b823e842f0394ba395f511820e6c69b82172e6e196cba790eb11761b8ca16cbd51faa2d5ca2e8ae30606440450942179d8a5d1441d94a91c3e085c384800d295e4cbc9a48579285934de0729747073623043b7975301d25cdc32d892505de23b482186d10daa005403c94f708f211ecba7841108620a6c10484e5006e3f040e9835506b23ed400688bb00aa20f437180e10e962a2c64c89f12e0e3f5469b8b56ae0f5c1c583575381ca0e6cafa8ec52e8a20eca548e1f086210bc01b8523288250b42bc84069077153c41d5745aea62ed4ba28b7caea73f545e78b7f176e57b6a048b909e7f57b479f8108aea32dfc5c88a4b161110fe3298ae10206218c14a829b08e60b2421f4863ad221f9cb00828d10c55d3e44a89c109cd5d3641f8bc8868b0d143a4574b81560152acbcb7f095e565ab82cb5117165574aa38b03167223dc79e970514a15d265e7958b8ffe2dfcac58b6aa887510c4815747abea1ec2ba2cba9171e17cc2ce8bcd2e7f133c2c78ef8ab17562c76e55f5abea2f02a07ce2b1a32503aafac0e50f5657d407287a5176e1b945ea8fd516ae1eac592876f16fe5d14b9b91012e7d))) (q (q (ReplayFast.packedGroup 6 0x23ac9f789232bae022c45f819301561becb8c88bb18ca0684006805300a233642718406a7df022c0558f5f0c4a4d8e5bf8b6b17aa2d5cbab8baa9c1316a470450098a961cd2045cbd517222d5c04580ab032640246438fd5124a44c41819052a3ef3a1468c91fca0a7414c5e05009811640245ea8b9116ae02ac5bf8f1107ce381c59f93ef161130c6032836d186140265ea8b5717222f048048fd51e22414e014820d175644045bf9545179e3a145718a47144a284c8fe91170dde1bc4499894f0026163c3bd95f0a0132d5c055808b0052248c6afc2f519bf0e84b49408b81162f521f7c62d20a504ce36988ee8117022c5ab410980ca17e452389d919be0fbc19a408b96d60f9c0558193011604cc5c8810920121bec8f0830316fe357c58451e1918218b49b141338212064caa38b5716d62f045c880ab1e2218e45bf859d0df60f9c3dc8fd5179e478459f967106d247dc09987eb1b3104ce1b483e726e24eb4a698ae315ba2ba40338a1313de252c37881330771551e5ab810920132e445e08b7f0b3a59ac5e4971b15b90426045819301562484084902f263e53345c88bc116d62d5c8048b7ea99b1bec40994318e6a1cdc833c53f22c540262ce83e71faa2c241818dbd13aa40244e54109815604245c85053874a23c2084cf1120ce22d488a8f6f2a3a04248298b4116b22bcc59483e727df02141b68dd48213248431688f1074a005c06b818102f620d408487350012365288ac8b50ca603a429f88290e6943f655d8c14a0cf3c4449088eb11d20d9c316905316822d6457991151651414e7888b5707ce2dfc59f8b090872278c6808dbc8117022c5ea4f2387b60c0c2f9806506fe43e22e6ca4713ca3c9c2508e9e81172f040558b5700523c8c49690fd1e462d5caa2819301562dfc2e690530df602bcb8c8c65035e2eac1f38b6b28ba2b8c5728ae7148e27645128a5314ea2e4437d8e2901153c8e5ab8193015655145bf945d15ba3c8c37186fb1792440447d4f239722517456e8ae3148e1674715849f0e6a204cb8d8bc89b331cd439b853f03920714a184d5f80ca0dfc2838d5f2759022e75b859d1c56127c39a87eb11b2044404584cf2d7a3d642c7877b1c2a5394344868b0d7a140459b8ef51b31022e2ce8e2b11ee551c18191172d7a12842ec93ef0d16022c37890669b330b6454e4b638e72127c7154b37908e452a2e6c8f71e225514a668f230b3a2b8c5728a8d14263adc5b186ed166e2e8c6cc84130b99556e29f931dac924b9c3f345cd86d20c0c47b968122f23b9457186890b99481e1d288eaa1fb230498e5053aeb22eaa804c6ed17912d3680486bc87df06bc87e413387de04ca104ccf10871064e5ea8193015608246638b4c84132edc5ab82091781381e492862d20a509d618483e706da141a104c193169a24940558c870dca064c5a6892504ea02ac3ba920711e20e8c78882092e092d365db8b57178209d4ba4443986120dcc7034275832602ac490843906ce2dfc13a839707420e8c6638f11169a2d2c5998b8515fa445604283e71ba92d3678896cb169a1b9488a965d1625445647b85f5222909d60c98921015609d445f84b18c4223a213ac43916fe12c41cd839d04ea2d2c5a6cb452ab62c345a68af084eb10e4258839d07362dfc13a8bad2d972e1c58d8aff2c7f16745a6c5f9256909d65db843909620e745bf836704e912c621c8b7f06ce12c45a68b4b2ab62d0459386e52c7e0e9478896cb161958fe5a28b4d15e217e425784cf1e7a294464c8cde89632f045db819317221b9447b8b7f124202ac2ce8f11146e2a2c2fa84b0ac772294451881910d1481e47b862d240d44562ce86e5222910e621c8b56a5a3074c53f975f04894ad61c192d08873064c0558921087223dc64392b4a81f0bd41238249033a515c0e7847b05323e0a95acbc1176e02ac0c9892111e218b431092078dca481a36ec2f5048e09240ce820b058e0b1445186dd08f110e60c992b50871481e8808b9116122cfc2679206a56b02ac49088c111d5445688a84b084eb0f9c372830304e9363654691a71a2a06bc95a4439832602ac49088f10c5a1884356963b281e2eb45af8d8d16662bf420983730b3a021418484cf0871503e0c980ab124223c4310862d2c7617c4b1f8b87095e503ab1fc92111e21884b1f576186d20db4579427591ee2c24032832f04ea2752b1dcb5915ea592c5958b6d06120dccb1d8c36aebf06bc636575d9be22bc2b90ca81148e5c849558edd16055d6e1848fc91e3d5d1e1d095648327064c5e05323a64622b4778419397aa064c7ea8bcf03de2edab99c62511dd59161d28b08a81b5ccc5b544b18b3a1b944e48c39095e1dd4b0395190e3a20f4a06419397822eac25888bf2e6a12c4312819312465d1c5db44b18326248c25880ab2c8a2304ba288eeaeb32f545b5975796120c0c6f844b196ae17c418184b0ae8f5d1c5ab57559a324aaaba3cb7f17aa0c0c7ea968115c6291cb9097339be22c22b90caf32de7019476c44b1ae422dfa0c9c0ab09622f04b9996f3117e23a42f8862516ae2eacba38192aea72dfcba7cb6b2ce2341c584419396fe064c5ea574787362f865f094412b155bceb79974587365592b99c8eb118222fcb79572197aa2edc8808fd52e3f1b94b83c4af290d5bce5ab963f178159165ab963f97aa) (ReplayFast.packedGroup 6 0x1a04bbad549179d5dce3ba8bb6a7f70bfc9fd8f10aee331145e757139c62391421c54c7a6b22eda89dca55093e44ea7ddcc1117a53b3e1cc94c698235c4c7678fbb0d022f045bf86f10dde22b45c895c92d7a294464c8f5918215da65db881b17913eee5e08b571d9e19647dd5765a92623a2b40c8e911e223041d34fbbae261a047dd52e5924a381c0c283a30c5a1eac00b932901be0374049803700ee0bb421792e4a81f0e84a0792ce9f772dfc7dd8b90a9270844478505396d636f45844fbb8b3a0c0c5ea88f72ed13e0617597649d9f5c4c7678bc129265a045ab8b91114e524c3728f81115e414c5ea4f819afe1a047dd87a51f0200a27ddd545176a5c0c1f38f7f2a5d3e0649183a105ea3eec35581591f01524e5ab8b9100521bb43729493176e1ea4aad8bc8a9272dfc3408bab29262f52b40d62320b638f2a49c8ad114e17ccb40917915c6291c52990310ba53c864518f2111393b3e5e097131d9e2e445ab8b7f0b3a1a04181949320b637ccbb4ca3714a25af2a49c6812a8a524c5ea5569a3fa2c22791cb091c622cfa767cb572e265da45bf8ecf0d022f545c88f23015e2eacaa28bcf1a4608745db95692ab55dbe41f9704aedb0dfc577576b874a3d52bb4cb571d9e2f5401487ab2d95064e3d28192a40f24543d59206aecf445cb634ecf96ae2dfc5c8859d1d9d524e47b830329255d963d5889c982303a42de911704ee3042bb1c95512b224cc4d3805f065e0ccc1be81c0aebf105cadd5757a04231ac60d973380ce16f2635c803037e31aab89c04717a55aee4569712acdb37ccb364fe58bee3f92aa4d5c92a910cee3bf833a9b6717cc6d941898cb20622b30c60d2cc1043e003810e8e37185438d4c31860230c287fc00721fd33d630c8cf482a705640a9491192223f4ab1ec8232c79581e3ba9606aaf71374abd559b8efa566ab55c59f2ead5096189942494bf197c52f527782d649daa8cc7752d5551ce2fa95189d9b30a476650cf8bf6433aa07c927281d4c1e08393069b6716746d953db8dda4f6a0c4c919031107ee1b481fa871f1e5c1c750958bea4252087d473021d26de1c189b693ef1ddc4fb51ff8c0e47faae3c5f32e6543fe18990fe9ea71dc47a95533aa66381aad2d3132b8d3e164798f84a94b15d4b5d52eb8bee56922fec5fd25d533d63cb8cf4a7831e449e05491918e52920a9c03102a524464889490983f1f6460f544b83be512a0f1c6f103c52fce4798bf2ae231becb88557b8e0655ea7a4c7071e91574e45f95d2a56b183c95a57598c1a38caa6bc8c529ad53ae00594eaa9fb1bb4a7e55038c32540aa5fd4bf01b153e63c294f8aeaf23d432352b18c164ac2a1fc00b287d4eb618193ac9c0b0c04702506b94be41aab5ec5f52d795a2e462968a83b31bc40ec5501916a5402a7bc39329ed5d263b988d2a973231ca5c544f8a9e513aa11c6ff284541ce4639072a58717ec9615425918e5092745c3851d153fde3848ff6ae531104bb054af8dfe5ca28cbc8cb232d492e46394ae97cf23145f351918a62492a03ac5c700e93b8e37c9190878b0f1477152ed89264bb2989c29b26255d1e60d895517ee078c4994ecf860623dc7678e84ae8b16746e986b50d7a1a2c0b7523780ce48dab9ac81b21e55cce03390f8acd71a2cb00c1650d6d078e42381e30e95578e4228bf6abab212c0f3955e9b3336fc88193bc92d3204c4b4408b9d9e5a02023c0ab011659ac02386591b32556c82d88bf2e6a1894b9f555b8df6206c39a917faab61cda874c3db1c51366604580470156559487486fb10363662874d66b22fd348e5c88bc117922dac5d58bcf107e1bb43bd84cf240a163cae08345151a1a243458ab1077e0b6c1698d22988b2f04622877d16492f8671e8bb717822f245e7974d21d1011e5f0808b121a30ac331891701565ccc02388c101162f8448b966b0156578c50c839d2baa23baaf1c08b17c2245cab2808b17c2245c48c8bb7008e2304b3580ab0736578c4774f2397222c245b58f231755011e0458c2b04ee2f844868663122e2464b3580ab2c02011cb99d56503921cdc39e86fd0979011eab283a5008e4f3e45f9732808f38f47888df3176e2e445bf8bc116ae2f245b58bab2ce22cfc5e7974d0ee21fb41b493cf0d16011ab00cbe101162434615891701565804b9b81c92ac95cdeb9b8736ac03022c5f08917123237cc71e9601117e5cd4b35808b17c2245c48c973f976e578eaf18bce97c3022c055865917c22304ba288ea9a0f2c246838b6a97c3022c05586630cca30ac5f0910b19ae0a5c46f97378e7a5c6637e8d9497c359ac0558be12aca0e9447588f1117e57562f8955d979e2dfc5db8b9117822eac880973e97c359ac04580ab2e325574aea88bf11d217c45f04e259c4a2edaaeacdf32ba955766158d7d052a0a643318cad0742571caae8240ae3338f46f9966b01562f3c5db9601117e23a4af1c5f12bc55c163f69338ac033c44a988b7f2ce258042ce89cb148616f40328b08ad972454b2ec6592cb959ae04586592cd5064e48a910b104a064c37e8c2b052e0a4c78a952d114959ae0458915015659763318665185633e448982932be322947dc8596aa8f456c6788fb2a9a70cbc47d89d48327198c41288de8117022cb9b81932e8e064c9b183a52ac94fbe3c1877b163d064e04588bf0156)) (q (ReplayFast.packedGroup 6 0x344308107014210d466c933d9a1e0d8299bc315062e0034486964d1d214b8e31288bf1432026c9b686a1269217aa769cb7f17564b8c769892d001e22fc69e82ff266e503445f8d3d062e0c5437d8625002e23a400692b90a4a1274a9d88d9025203fc09686530bc6035a99bd2e31da624b400788bf1a7a0bfcbb5940ca5c72f54769d27d0df6206c6148ed2996332c4abe512388f610b4971400f801e2e427ddcd1b120d357e8918dd2801f003c5e04cdfa29a00da007cb7f17563eec6af800f0be6337c5db86e5164a1ddc9ec4cdf9afe248c17a87ab19bd3f66592933716113eeeaae8d5f801e3eecb118fd91abe2dfc5d58bc117aa55dc99e89230f4a594c45a88eb11d259661d18630aca75dec5458bc9164a1bb4b294d5f801e248c3d296231abd4cf68988b3e9fb31e9437d89691026533449187a505ea41dc4524fbb9782003cb118fbb17562f3c5e4933d17a93eee4658fbb0df6596418a8317001a14947ec88d901fe5ddc329565991963eec007962324fa51dca35842d085600dc29197750d02194c07f867e9fb314947488fd90fc1571e7f48bd4aabb2eac5bf85f32ab955fea928026aa6f1494a9d96492a6e4f72a72c023004220da804c827201151465e08b6b17aa2f3c5e48b3f164a56fcba6877d2b362a24717527d8df6207428e96492d2254dc28b957ea12b1cec1ab8736801f003c5c84ed398560994abe962b1963193c1e942b38ef649f2007c00f17810666344868b12ca250451891910f9a1f1c0cc82b2801f2eac0078b6a945f28bc35e421d944e32c44b2400f96fe232c7dd800f043a327c2ce8ed328a22f3c1f687a5212a0c04a728ae3148e27647938e29093e06bcbc887392aee1b8c50954e587da47ac48387eb29ca550a84ac5f30b3a42545718ae7148e294c53a8f272556445c888966b093e5e445e484cf10963c042ec545191963eec007821d193e2f52769c5f30b3a21ac42388452e9a24b45ea86fb07da3b4c52389d913ca5ccc7939117093e571c7149265035e2fdc39c87a9164a3d642509450ab8f4aac58485f3222e3c9c2ce9733167e23048ff8f5909425dac345965916493b4e1f685f314e22b8cb35909523d62fdc1808369100e2014ae38c1a993f064c5e7883d0e1a20fcba697690df61f843f1853f04ca09b4616421d96d608745d545b7a3d209c210ec00f0b6e2dfc2f9821d15c62ac4538859d11963eec267978f17aa2c9484a83ed23d60df43c181df06024a34483966b0fd61d3cae38bc9114e2a2c37d8ed31932327c3448f590f4a3d32bc7c1932f1e4fbc2c788772eaf0b6c59254e58df6327a881cbd516120fb46f888ab120d43e620c82d308a116de007821d15c62dfc4658fbb21f216da64fc3ed0e6e327c39a50f98ef61ea4bc7909517aa0fb48f58dbf179e1facaa186fb2f221cdc64fc49f035e3c9c64f8e28a12b2f5459f88c1061e36fc69e95429a470c3caa08c4d0dfa00322dbc00f16fe08745718ab111963eec69187a9161247f45218c6f1a7e16dcbab4d238f52348c84a8b3f148631bc2db50958b3a17ccb9984cf0f52348c59f830106d216dc5458a911526340463f8a1713d64254b5e92650d123d34435819317aa0fb487c8e29220636fa7a6cbcf25ee0efa2dbc4cf0be6500c69f874f29ca5af42db8f4ca9cb1b8c45385f314a22954bbd8bd503262f3c2c794e49a4702bc2f988cb1f7623041878d3d1a46064c5ea95771b7d1736460830f06b908765b585cd0ef62eac546940316fe294c4658fbb0be65e4cbca8b09099e5af49b4874f0d1201ec0e98c47043a2cfaa01c4d328055e562f9898300ca05b46bd8b24af272dfc2f98a8d14a6232c7dd84cf2d7a34fc9b4874f0d121bbc03d81d3188e388c59f57578dc65aeeaa08b3e9fbb133c7ee4751810e4e3a2e6d7570b9a1e0c59245cd96fe003c4658fbb1756291c793849f2f26291c79385f3151a294c2ce8bc9099e128437685d90b9a1d4403d8b3f03a6388a2e6ca530b3a174c34485d90286291c88b8a8d06020da462085cd2d761d42babcbab16fe003c5238f27093e5d5cbc9cbcf2f231e948b55757951a5d5abc7c193179d5d5e7358bc8ac0f0c045094e0f9c1e47aa007c00f176d4f7e0b486b6801f003c5c8536b8c0e12bc3b886e51502291c9ef400f9782003c5d5421d91820c3c1ce8360801f2dfc00786e50b3a1dc42f9821d2f1e1a243458a23144229fc64c8c6f2eae38449b59606af1f133c7584e2391820c3c711400f801e2f3abc6c52507995e2e29287e8ad771064b5d57899d8a20ea007c8cb1f76003cbc2c9150cc619946148cf9122530d618b8d1123d24f4c02a400f97aa21ac5e08b7f17222eacaa28b6b176e1b94bc288ab1be22c24bc48b3f073a133c2578775186a585c9ec8a43149206bc3d58c6f144e384427f81d3001e0912bc4cb7f175622ac1f6954517220da487c95c72f1229c4571966b121634cc52b880912aa1a244b081e708324be44f18d0122060cb2bc4cb7f2a8a2e4487c8a4713b254fcbc3d6eb06595e165bf8dbf15c6291c257953eaf07148c9ff830caf0355dc8808bd5167e3fa418093ecac4300c408286530a823f14762867f07aa04b498396210a52002c13856218a4a5882bbfc62d26515df647b8bd4aef7326466593571e4d5de612482450572082a8b5c6fb22d5293e5278a42aeef) (ReplayFast.packedGroup 6 0x64c33c83a103121894ab38fd10bd24f7404a800d14325e24a9d4679874224646be83fb050e30acad282ef224506260c98429031224441878397001e3cc42e68861117e55044be81a7001a08147e682b9057e0f5c7ad847912465b9a0c4c00f032622fc1cb8ce1014610a4430830f1e624fcc64f9395006e003428f84d90ca603fc0c4867f0a8e152c2a7857d112a19e449182f50f56229299ec8bf01360e7499e8f30aa6f0bac0fa8246868b2efc5da86e52a6d064e0078193068a571448a973b2cb957169b195652acf1eac55c53c38dfe4f0aaaed68507a949ae38385252a4e215c935554d914a226c15e82f69433126c24c955483270d14bc28193001e2f545bf8b6b17562c94303954d14322c24baa9102aa9b2f541f68bc10f060df45bf8b3f03be0c048898bb726d62f24abb86ed251a3eec571805f00ce291c4ec89e5151a38a483792f929fa394c0d8841b109243429eacb7d176a12bcaa64193868a1eacb658bd517562dfc0c99589001e2ae4aae93d4aaab574c32955378eea31b28aac31522a950360e79778a7e722fc1cd8c9f2a4d4fbe5718dbe878f245498f4193868a1eac0078193078e2ae45bf8bab17aa4f566cd8b3ea79b181c30a8af49da717942f4932f1da54dae45f86fb2f22204c29f914d2d72549c3295339906a1cd2974c8bf1eaa1eac55c80150df65e444098d3d0a7e453418a87e10416221c12343c7861e0e6c9b686fd0dfe003408380a110c20154a5e86a125d10d161a283c72ac916d62da832e9e9b268c0e04ab9874a4f3a1a2cab9078e0d14712cbab2ea62d5a1a2c3c7008e2ae4340800f117e18941d293cf1fa21dbc1068b572ce22f045bf8b6b17562f3c59f8bb706d20d144228e2513ca289497c87471d6138961ed8607141229c485d844d274e422497b434587b61b94257968d037e2f3c5d5858f0c0e0da499c880126d628245388ab11bb642ec8448f4d153a13341a24ab9a7aa003c9f986251572003c9f9862527aa4f341e388bf27de38929f9d3d5002e4f341e3800f117e50347128ab927df4fbcb3995670df622ec17f8b7f00525d729ead3cd125a003c1e380470d461a8445f839b221600dcb7381f527e6178447653cda79a4f5400795370c4a2ae2a9bd3cd002e4f54007940d15732c6c5e08b7f16d62eac5e78b2516125d34008816d0c16019493f8ab913120df4061540d917e026c1ce90ffa1fe049a9e6c39b27aa003c1e380470d461a84a0686250bc200549e687a917c14f3601b81f5279a0d6aa06c39b27aa003c45f8fd117c14fbe0148b40a7ab0f1c00793d527de1ec4712839d279d38965ab8b7f17560c0c71253ef801e0f1c02386a30d4222fc1cd93ef0bc257149f9c36106b622e4188831308760b04164978b00194fbe00783c7008e1a8434088bf2a4e4fbc5ab8b7f16d62eac5e78b0906060f6c0b6860b0b1e36f435d8a7513b94fbe04d8ecf0bd60b04164932f26921fa29eac0470d421bec40d955496374fbc5dd87951635442e1cd8f549dd34fcc3294d9b860250321e3cd9b078e575a70dc57d0cc6166a64fc30f08664f521e3cb7f1b360f1c64f4de586d2379264fce3d17822edc5d58bcf2ede2f221e3c3c7193e2dfa1e3c3c70dfe1bf400686630cca30ac6ca8c2919ae442c95188e105161cf26c1c1c90e79327e1e386ff0dfa22e46cd800f117e00340838c9f0d421a8c01b8d831c363ba4a80807b17822dac5d58b3f164a2c241b4830103be181c00880651bf13ba637e86ff1d9b003404a95009c37041c50c80a1086601541e8812b00f1360e00788bf1b360f1c37e86ff001a041c64f86a10d4600dc3d488e91856243c12e92a2993f17942f48e1b0ae2194a1e3cb7f001e22fc45d82ff26da54dc1e386251b062fac4708737035e2f0459f8b2516124fbc76643c7aa6e003c9b688bf11760c5c18a82ff1dd2549c3328c2b0c9a335c6278c9f05760f1c1d381af1ebe1dbc5e08b3f164a2c24766c1df136d327ea9b8017001e22fc45d8317062a4db4774952705fe198c3328c2b1d9a193403b8d5704ba0f4ca8a80d708220d9c03d8bab17822dac5e78b3f164a327c9f7834124fe5ade75b89e69dd322fc00685e50bd23ba42488497013241e432986630cca3b347b7818b2216238ca8a55378f5254a63328c2b19ae4dee0e487369dd317942f484971da746ec3294d9b96fe3b4c1d8800f1b362404774937b0e0e1c24a94800ca6f73b4c6cd8901001e4deca9b800d001e22fc9e155379da654dc6cd537b862e4deaa94d3e3020e3364a5e954e83a30a640e8537ba7c6041c66c9775020e3364b108fc52f123dcc01b4ee99b3624044968ed31756003c9bd88b90e0e1c24006810719b25adc3128ee90d46178401b805504d654a403c4ee99f8a3ba2b5bc901117e48345e08b6b176e440cb908ae2a6f7366c7698901001e5adca9b978f2e7e4deabc9c2bd048d4dee00788bf2f124deabc7c8bf2d6154de48097892a6d5dde14d840eaeeb1a8c01b826b2ae64a8cb68c29b10755ade6cd8901125a003c907c8bf241d4dee13693190fc6148c997886705925adc2f24d658136359299bc54d0985366e0078d9b17a928661878a19073a3cc435094bc9b3722fcb2693372c9a22e46cd8107121e33641ea937b1dd1594e7128baaac9b5b44afc5337a66e22eaaaec8bf061e4db41cd8fcd0e12)))) (q (q (q (ReplayFast.packedGroup 6 0x232c0f78c1085cb0b94b334efb87460614bbf4db9924a430c21483970d9211e42e682b9006d07be00781ef0d02196477d800f01d207bc32d864b0d0236e4998c6fb04ca23643f3527d8c5a48343d888e89df72dfc5ea8bc117224404ae18bcf176e37249988edc9b732f0446ecbcf0ef657021aac6fb2a8107be00786591b720d546dc800f03de49f432b80e92756230446e84111df54eae1d087a905de0724703936b802a092246ed477116e22d4492948f11160f3c1448abb29da237439b4c219ffa308439a527d9b72003c0f7892519a649f420884291df549f600781ef124a334c32c8db9245a348c8809577178232f665e8bc89b7307bc00786591b72195c07494772c2a49f4216842b006e4dac38494f2a6d72dfcb1594492e1949f607496151ec253ca7f3c301275536e600781ef24fa1bec32d80e911b20994b15957d0c9e420a0f7c00f0cb207bc6dc88c11fce0d5445b88b50cae03a4132950724d210f4b15936b183e2b82a83c8b7116a51ac98b93130c9e1f9a7f3c00f0cb207bc6dc88b5116e23047f3957717822e448808bcf17922cfc3bd84cf2d453f9e0078fe7087a55cca82c81f01d13f9e93e800f245a51ac7f3800d2d3603fc46c8457213d3f9e29280e9262655f26dcc00f0cb23f9c5bf8bd51782570c5e78bb70ffe36e2a79c00d0e0e149432b84c315c22254b8e84e6a8931fac41e944197822e449fb8bb6a7ff0c3c7e69155001a041c91686530a4652f27f3c00f0cae4ffc0f794411fce10f401a8e9501d219649e1800d0dfa22ec1e494510ca61ea429f8ffc9fcf003c32c93ff2aee4f0caa086e30dfa003408386530a0a2f045c88bcf17922f54adf8fe72a0e4812a20c00f01d24ffc32c922d2786348c00686fd28a21ea47fe849f2c353bee58d8efaa7ff003c32c86fb0cb603a446c957d2c564f0c292922d001907be0078659006604140f788b5116e194c32b80e9262e14fc0a58e5d1ffa0d549b5d62b04ca49ae98983d49ffb1ce414c873483df003c32c81ef1ffa0d565e0977306a9448e8aa800d00f24c1a7fec00f0cb21b6c0f78bd503262cfc019803101d24554132800d25464c1c1ec805716d62dfc7fe8ae3148e448c92ec30106d23eea891c8a92b8616f27fecbcf24ba2eda0f7c00f0cb2064c7fe81ef24d64dac3e8810500661ea432b80e90392448a9b5c105245a02a436a815aa4d7003c0c98ffd24fa1b6c25e926b0fa14ba636d8105245a5a6c006526bae2a03a236dc03100665e320f7c00f03263ff40f787d1020a00cc3d488e90db6195c0748e95039202a40ad91238ca6581429486fd0e713ff6019800f0c5a05ec0f78679002e3ff40aa80d7025a01dc32b8e949ffb003c316803302f651240828659245a25f43168679002e194c9e1865b0a7e01dc83c88e301bd19e61d28fd083df00cc0188867020a1bec32d80e911b20994b1596fc83270414187843523d203a20c4c0332c41003e007819303de22fcb4281892ac907be0f7800f0312011c0c986792dce24646be8665050e3ff46159313052a11ec1d091228cf307bc0c996232bad07be0c9800f031222fc33c81ef12465a141439123ab1600a4b398b4b279a51026ffc7ff176d07be0c9818920b619e45ea8fd5176e2f040f78bce8cf3003c45f86fb11760624ab2819320b60bfc37d8189008e003c45f83a11fa21ea431280152a4e0ba41238249057e0b1c0d787e30fd62f54a828fd5120a2b8c4ec8b7f16120cce03283328313448c6ff9589001e064c33c91231bfe0624aeb8923050e1a8c35088bf27861e9447588e90bc2034c00695270dfa10ac176907920ee228c25b82c32cce3d6c84140d3862e041c01b80552aba04ac06952298c4a17926b8cb25167e2edc701836b037a0c04b434189832648a489181891bfe56240078923050e22fc3d288eb2b8a1164216842b2d1200dc33f8d7127fd48a6891800f1d8a37fc33c8193117e5b9c9e18fd724521bf40068107245a194c215854104e251dc9515229917e4f0c0e58737257230b26ffd1230326003c974922924d637fc45f9155001937fe35186a11bfe4f8a914c00f117e53cc8aa95a5102e48a2974d12325d2064c00788bf26d61a8435191552cb94dae9749123001e22fc8aa9552a5d3003c89188bf27864dac93e8d3d062e569435186a1032637fc0079123117e4f0c9b5927d1a7a0c5cad286a30d42064ca3b803704d619341e95123832635fcb11905b17c119e600781930cf222fc891968525d2575ab5ccb3d06022cf4583969386da3952974c00f117e064cb4286a30d4219e48aa92e92cb95a161d089230f5623aab2ec037085609ac9f1800d0e0e149460a87e90fd620f45e08bcf176e1b946a152e9801e22fc8aa8193074206247e887a925d2189493e801528ee5de40e4802701fe549c215826b07a5448e0078193074219e40c491232cba5b9c49182f50f565a4ab2ec00f074219e445f8cd31fa21ea49e18625002a571421584610416091aae2c00f117e4f0c762922d281a029469b85ef0ca6003407f8a19092219fc2a78734a81b00cc0188105079a09c42a09082a247003c0c9867903120e8476288bf22aa448cae280152aa61eaca065553801e4f740c481932f12554c50c953aab8b003c45f9155032619e46698d3d12460c5c93e95a58cfe4fce07f95590ca5448e00788bf22aa) (ReplayFast.packedGroup 6 0x34f2273c3ed1b1d081ea72977683df1a6c9744187862e3492053c8cb1822061c0f7800f2622029c21684290856081c46d80171e3600dc5de87d110aa53b47c04207801e24843d280370a86220c7dc40a783de003c9888187040e00d401892e50ace236c0538bbd09ce215c3e8ce3d2aee5bfc61244e783de061c1038567001e236c01a803125ca4c440538bbd09ce1f443b788391c7a55dc612cbc11722133c6b840a791820e5c6dc8ce1245a029a3e8c2ed1242152445186d92ccd159e176800f12421e943e88d1d058651dcb3383cf030622dc41a8f8311d1081e0f7800f2622061c1d889210ace20f410388db002e30949ea8f1b27fa4e6c01b885528822ef659583012225081e007892122621e947038015040e533443485431a3a3ee4a3b8f791069159e0f7800f2622061c49087d111b6005c5de876f184a38fc71e95771e364ff491680a91eae00dc7c0856718a6195ca3b83cf05fe0c540068eef190213146b8911396da2dd4a8c8b729f03164cb0480e89e3754cc34d8efa9c7f195caf088b927fa5e0c9748036984b23041878397208633841ae92c727a12ef600793111242381c64393fd245a02a47ab80370dbb164c36e48db92421eaca0783ef00291f46007892122621e947038015040e1b742ca9477110622743e882f31576072c18a83ce910720a407447d18f4a3c54a2487368dbb228c2a1c2f301d1081e49083a10dba4b3a0c3c1871f0207bc0079311222a0ec4490820705860b2416391232225081e0c38f8103de003c98891150762220c103800f0d82081c0c3803509ce3e040f7800f262244541d889210a8620e488993111242230418790431c7e3c6c1b282bf05720f3c1eb87d1114120e613586572a1e3094b7e810711b5150e451889b056e0b9ca87856710725ddc2a1854d079e4a8c45c83151779543e40b8f9d098603fca8788daa2472304187904306ca4b1c1eb4207830e3e040f7800f262244541d88207110710cc889420791061dbc0c3803509ce3e040f7800f2622445491682072b06236c88a8e3d1f022dfcae195a4840f2484074825d05ce228416593131ed60f3c18782069107061c7c081ef001e4c4488a83b11106444a46dd00b112a0032441c03126222484460830f208610cc91680a706ca0afc15c83cf07ae22743e8c0ff2eed061e00781ef26224ff43e889212b12562c4418187087a00cc0a588690dc21b6c32d862d11b6448a0c9d3070019061e00781ef222a3e049fe87d12b16220c3b789212086064c01b88551c7a196c0c386e10be22dfcad2d3d9176d562e00781ef262244547c083b12226003c490830f032600dc2c995a511420bdc14982892b1556969888193061e53b42b38c532eee562e1ea864f1902550424c84e4ab13003c0f79311222a3e049fe83b1124248b4ac4939b2226230418790432a82029c1b281a70409562600781ef262244547c093fd07625624889d3d517822dfc5b58bb7167e2c941f683690602444a629cf9918a6002c01b84e5190156260079311245a2484460830f2086064ca798037014e164c1b288a1040a4c4c7b547d19f0256243e881ef001e4c4488a8f812b12562c4908193006e164ca55883d10aa51045bf558b971e2df45da8b232c7e2c1aac4c1ef001e24843169764a9e70bdc1448293079d4e6e01992e910d147ce14c81ce9f0307bc8f982eb0062003c49087ab07de005498f939b24d2547cac58f80a73707bc8f982eb006200d400789210f560fbc00a911526224e6c47494f32b124bfcac5c243053203a2ac4c6d1114553ce00789211f0220f442b8b7f17aa51067f49440a7370bac3d588b727363e042a4931701fe009cbbb966ea73700c401a82c325fe0f5c1e7824301fe115a8f9c00f03de24843d583ef002a4c7c98891f3087a00dc32d80e905e23ee414782992eee090c9cd83cea3e707bc3d5800f124200cc8f9886929e61b44aa9c89b11460a5407454f3820a1eac988892111d2196c07488b705e22274147977707a947ce00781ef23e653b640c80e8a3e7003c0f7803312421eac8f980e905e258ec9d5c6d1292547ce00781ef12421eac47491f305e203a28f9c00f12421b444525115801e07bc9d591150d321a6ca7694f3006e1a6c3d28921074e5a0447586c723e649a4a83c2bb114553cea76800f222a1a6c34c93ab03de1e94490862d11d200dc8f9926905761b0445153b9801641e28f9c8b7116a4c448f980ff18ce115c9dc51f38cb647caa76c00f222a1a6c34c94f303dd363e5bf8b91167e363c58454b190261bec8a65115a75607bc3d2800f124253b488a8035087a52c4aa9865b01d220d47dc83a705120a4cb6c88eaa9631e94490865b01d220d41788fb8a22b003c0f794ed2756541caa987a5262224841d380372d0223ac45a88b7222a03fc41a8c6708ae2aec1e786d12961554e00b87a52622248431688e9116a22dc88a80ff2a3a3dbc63380d708ae2aec1e79269087a0aec36c88a2aa0f003ca79c7a512420fbc00a803705d6347432d82eb0f4a20d40138f8103924bfc12154ed8f4a003c49080330062041488a88e929da21a432d86d1106a226aa76d7910db636529d5c1ef0f4a003c49088c111d21afc00781ef12421e949d585930cae196c0748835114a0a4478a8c672893125425e53ab801e07bc98881932b6e23049168d2283df)) (q (ReplayFast.packedGroup 6 0x22f43b3834f03f223bc5bf85f11aee56927c0c79b2dcd3a56291885d18c10b16162831518ae003a6dcc3150cc630ac614856384c20f52162c4670312003c45e96af1176158c0064189801e06243808f8103a3041cb3d8e948313119ca6e82c5001e36e43cd96e7001e36e43cd87a303120b1418a800f2c4200dc13381d1259936e62338189062a0b1400788bd1b1f350c216962083272ba44a58b6b20ea2c920c4c46729ba0b1400781890f365b9c007879b058a119c0c9810707960034bc48c148327003c3cd82c508ce194c2a085252f1219fcab9812d032506261628467001e22f46a18d25222a04140c48653092e309a692c1051a49350e50c8d0f18c61d92692c6531f8a1504292867f001a04b418b875daaba4c1a162c00f1b72119c0078eef05890f261648864858b22f4b57875d117655041e486530cca349400684971b1e0b24162910c9a4b3494006475d917a003445d83c90cca194c69284972229119e007875d0f3e5e1491684672372358477792191a85119e3ae9785245a003c3cf88bd2372119c01a885919021d8c26d856b001a0c5480581f303463dac1eb80ff265a248c451846511d54cb63cf94f31e7620d45bf8b25176e12bc6c387ae88cf5e14916800f0f3e22f4996892324320c546cf8037020a0f4464388eb0746119ca17521992465e14007879f24323b14a06803705da216c790532d801e1e7c45e8d4300160c546cf8037020a0f5c0d184e10ed1350ebc2922d001e1e7c45e9219001a350c24b83cd0ca6216c07f87650cfe0ae42a78547113d4866916912327e63e726a1d7851d8a003c3cf88bd0ed21d8c42d92ff04e204147e283d2975f2e8c5e18eb1175d1d76007875d111a48b47c08d4324324cb4b7353d1911a5b9a5fdc4db17f5486601a8ec5117a1e6c64093d11fae1cdc39a819d0a9609c490c53d190ba402c82684db00193e068dc800e9dab0c54aa5800e9a87350c007875d111a48b47628fd72dce386e45e879b0e6e1cd488a84910a96309c00694771f19350e007875d111a350cbc491229a87223489188d901fe4bd43ec8652911b244448c8cd48ebb003c446875d1a8648b4bc493dd23723b547db8e1a9ddf0c54aa54ed5801e1d746a1922d237222349ee97892246386e70d831518ad386e762800d298612742a0867f25ea5a741384d43801e1d7444686631852350c26f84071daa46e470d4d438cc63bbc3808d429ddf30ac33188bd19624db445d8e95062a309c77794c32dd23e0488a4eef917a22ecaa083152986574a3aec00f0eba22e43818705001a041c91691e918551d763ae888d001e4cb4b738e1b801e00d401988bd0cc6130c45d8315062e309cb8e84db1dde386a996cfb719625e22972c30116654b8e5bf91d9964a2c2495a8bb68ebb22343ae97892dce003c891d2e92d3144563b48763058e2192889c8bd0f4607dc3b44ff9917a58ca6b8d66920151d760078db90eb9350e74a91b88ebb32c400788bd185622ec613831505fe19943318e95111a35c461480772bee005c2618d431f021d743ac8497079a194c018825d2a3a062c16582951226238406b8f1a9f0330ac658849d0c9e313c6c7c86524b1350e658800f117a30ac45d8c27111a35c4b1a95f70cc630a46c7943f079a131412e8f810eca20f415e829d0fd6350a7c0c25d2a8a0ae414e87eb17562dfc6bb8f8117162c7c5d88bc3037a1b9c25796169f033e047e5cbb71f071b9c9ec4f81975e12bc9fc8eb09a87350c5e74f79917a44347fc81a32d653c6eb298b7e9963198c6148c2b0cca20841328cb09c7f0e6c7e54d71801e35c46dcc7012372198c74a4d71801e1e8c44688bd0cca22ec18a8317001a34946b88d8f9856125c3278763189e21926b8c00f0f4622f41e681f70eca20f45e78d711a872edc5e486e71a8535c65e78bb70fda2f22692c8211d2128663b492ff0ec5223600788bd0df21e6c446936d278622ec18b800d29861da43b19555287e07dc2ba852510c92236007879b0df222f4446892d143200d4640800f0f3622f464186312ed640bc7e2932c94332234496922d12fb003c3cd88bd19061be4318976b205e25f40059079117612dc50c497d8df213844be8c64911b003c3cd86f9117a223464080350df21f446924d458aea15c43b14d258cc630a4afb932c99031d942bc8768911b2234007879b0df222f43318c2b2bee22ec7fe8a19897a568ca1f497dae7a1da2446c00f0f361f4637c952888db5ca4bb64217a8ee11d20a3c047006d032e20887d0814f24843d583ee808f0e6c64f400f801e029c45f86970c42011c492828721863b4a023c00f014e1a5c0238217117e1a5c31085e92026248447488ed265e1e943d580e90ca611b40a38ed301961b842c9888d11324d24b6e88ba828f1a5c809932f0ca62484310936d25c64d240a385930dc1085e053800f0d2e011c32c9013098a25f450c8e3b042e2f02629c4990019286600780a70d2e011c809932f0ca6041c45f80e908da19644be8b7f098a45549ff800d143230543f487eb107a2f046a28bb692fb22fc9e186970cb2404c997865b01d24cc43298107001a25f4248936d1ffa1ea4a284c25a4d2541c21e4c118dda1f225decbd511072f045e78b6b167e2c941f682db03be07ea41ccbd50fa32dfc5c88b6b167e2c241f68c308acf4764aae4543861e) (ReplayFast.packedGroup 6 0x51da099c0a9001e22f4099879f2f0a07341e283151b3e00dc34d8fc51a210f1600788bd015204cc3cf81cd2f0a1a041e288530a5e0b14262952301fe20e434d86a30d96003429287e12a8a1fac5c8910116d62f542e98f7f23d520e66a18553006d0f1600781332f0a02a41e280310d363b147e2827124250f1645e879f039a350c1e2800d006e1d660e88186878b22f43cf81cd001200dc363885b09ce248426188a2839b15dc2bd87628267003c777800f039a04cc05483c50d361a8c0ac8cb10eb21dbc3d1879b2a8a2dfc7e58bc88eb307340548133078a1a8c34d800f117a1a0488a84c52a8a2e448808bab20b22f3a36ecbaf16ed19465e78787176d0f1600780a9117a5abc00680370cb21aacabd864d189e30aa0e6c00f1dde003c09980a9039a1e6c32883c50ace00dc08286cb0dab003429297890fc20d5c3ac88948ca3003c0e6879b026602a41e296ad0acf4b3442f826b0fd2194429296d10acd0f1600781cd0f362f54abb83c51c762ff45b545b797aa0f1448241cd826602a400788bd039a24b42db88bb062e1b1c351897c8d8f1aaca618a188b6f073409980a9001e22f42db86c70d5628646a193e329851b1e2db81cd01520414365800d0a4a5e243f0883d001e22f449688e90be223ac351868116fe1b1c2628631074a35dc75c859d0ba62edc8128a508d97055c0ac8c348d8f57fc44a46bf8d56438c50c45b7839a04cc054800f117a44542db80310d4e07446a18187298516de09980a9006e1a8c0a9910c8b3316dc1eb41cd801e04cc05488bd0d2e1a6c50c8d432d5a154c0e896e7030e348c006849120f22f5434085990c5a07322ccc6790399154e42f826b0fd2061caac451992062f52273c2bd05721d92261c6c70d9623a21e2cae3150207be5bf8bcf1792373c5db41d1857e0b0c3b241cd89ce2daa0c4c6bf0d8623a2099c0a9001e22f401a876d0aee15ec3b187a3117655049d140a9801e062405487030e0a1c04099879f124207340f781d1001907be42c86dc839b248445e879f11d61c043828703039a24843cf8659006600d400688590b2648b4a55843d069e0d4471141338312003c05487010e0a1c0c45c8133124a33540e68659001e00cc0f7800d020e48b4214865b002e218c03c974a8267003c0548701026607360e891b88267062432c800f01521c0437c87050e0600cc01a800d020e48b43298411087a15d42b881330f460f12099c8bd0ece0d3c09988ea8153062400780a9039a1e7c49088590b26554a233cb91167e3ecc58443c597aa2edc71d8bcf16d6480c59241cd9daa07320f7c4df2025073600780a90312073432c88bd03de1e6c419835717f658ca0f7c1890cb2003c05481cd006a00cc45e8c811a8a194c32b80e9020e3dbc00681ef09b612741e2954104050f1645e849f03a655dc0fc80ad11760f1417f8bd5002a130c0e487370fd60a54481824915c60d9c52389e508ce37bc5c844679bce2db222fcae3148e10fe5bf95691721073642e970f01d102a60c4800f117a07343cf843f0152002c6cf80370197041477440a9801e06240e6892101d2195c054947705e6032c01b842d1ae63d5a054c189001e073421f81d1001a03a406583cd092e02a2065c9210f3e22f417384671b1102a628c800f117a07343cf8189087e07440f7865912421d8c50c876910b6041422f830f274623a405386d517aa02a4065815a88bf117c1e84519801e22f40e6879f031203a4490829326262294233c6d111d1117e20884350406029c41c443f90a603a4162c26510321f8a11fc3150016001c018842d10ca3de20e6ced5039907bea619012839b062432c800f03de3e040f781890cb2003c45e911503a2530c0068491092e195c32d80e9079a194c03b80311a8608fc7fe8833058a2494b619477291e0732162c1890cb220cc71d800f117a1d9415e80e904ba55dc16283cf053a0bfc18781af039a54741e28015048e0d9cba88bd512062b8c4ec83ed2e4d0f161d2843e858b003c45e8031078a22ea11fc25d2aee0ae40fb90791c7620cc0e68d77053a0f645ea890715c62a045db85532dc507be76a800f047e1e6c0c486590cae03a42cc81ef058a585401b931325990b16b34800d0a4a2b820f7c0e90042196401886db03de0034983814b062e01e4aca862d0dc108fe0c48659001e22f432b80e9047e350c9169123001a207c292803710be2b8211fc00f117a1b6cb584189801e0624bc2823f0e0a1c048dc810703a2194c76280350a32486211fc00f03121e7c23388bd058a001c00583151b3e363c01988591ac232043b181f303fe068ca4d8017087a02b449188a308be116422a88f107aa08fc3184d8f801e22f40c4879f058a0c54bc28d8f08cd34960118fc2858b003c0c4879f117a0b1442c8d450ec6194c26d959c858b0624bc28467001e22f43cf8d43085a055421a8105058a5884b028653062e003424b8763287e1da465d8d25221b2f245db86e72f0134963cf88bd1b021cd4115887d11d50b16bc2800f0f3e5e0c00788bd1a8610b46924189801e062401a82c50e061c14380800d020e194c2a0910d1d8a486633f8271025e4a8a886c189058a003c3828703001a041c32985710aea1be42a0870111721b8c01a803308ce22f461492a31f323f4cafc843d249641d43aa88e32a8a0d8404995f4a0eb))) (q (q (ReplayFast.packedGroup 6 0x175a1eec3dd1835492e3cd86f91431492638087a30b6d41fe1ec907ea4531dfc5d052198efe1e2c5d651d7a3ae3852891d08b0b1e4e9c13f89549daf16a445883751dae3a7a862c2f3113941d6a3788cea0b305447e1cfc30ca5409617596c09fbb01340064fcb839209027e1c571092e3ba27d9c73b0ede06bc655ccab119d1f360b6837325a91f2e3e587cc9f5b14d435a4fa7978e1b9c5da451589aa14527c0c6fb1ff93dfe2c7827f05661b94a8890a90e920a8c4aa84cd12c13de60e98d149ccf163c3bd84cf1442289c6378d491cce29cc6e484b30bb6211435d88ad0b5204d40b6874d188e3c027abc4cf010a3cf48d79369115a22c42d488450e9a30dc76bc41b18813b562c793b29d930bbc7d64eb9802e0352711c6ff038e1cda70dc2f104920a6444f4def976a48545914de782063ba23e5c8a70f9536e637c8d451e0e1cd4a728c209b3f52044684bb38f0e2eca5f6d1b917da00326c7c72f06ad346e68d87669ae31fb486288cc97f71c0c5fd8036978b1be425c93c32d611fd65e28bb317a22c843fa86e71dee1e3c6b88ae29b1305e476b47f5978a2ecc3fa8bd09afb5a841984d7387da45426b8ca81037a1c7a395c72b16d1348e0b5844e9073332c41c4d1b8e061382658c3112a95313e0fc94a0989b0c3c7f74c3586fa2bb2612c31118992ebe1f6925c971f0fb48f5830106d2346a544c62b0cf125f65408ce4911b04a40c548638dca0c04a1581bd2e8520e62c78a6f0d791d662e18ffc8633002400583191f991d5601b92ff2f250b2e12f82e3059501b603685c88b9f2b8c6658a530b9e4012395cb55167a104c3954209841202d2395cb5516d22ea459e8b072a8e2e3a047c08f0fca023c39587e88dbb18ac90646d5951249fa366c34119e25302112c5e111620892364ce791a7d1aae2f084cf115a3cf2353c5ff0efa3f722f0c4cf03be0ddc0429249285516de42f93088987138450c43c998ca41e40e5802509790f160fc839b27163d0a161c91711d108fe45e84dd24523b7a0c3c85f0fd104ce5578ef481a71b9cb8240a9801e02a409987030e0a1c04069810502b21b2a069c00f047e1e7c06981870403248c6434187830e034c11f9785001e1e7c09987010e0a1c0c45c80a904021a848dc80370866535a100c6ab0d4e00342bb856d0af6041c3b385991d8a07e417b92672626227a0c3c0d3001e08fc3cf81330e0602a434b869927fa138442d82010ecd034e007823f0f3e04cc05488bd030e0b0c49188eb11d20e8c8dc86310d42178406942c3830e08fcbc2800f02661c0438288b92372041c2a98fc52ab9061e007823f0f3e02a44908187078a4ff20c3c00f117a02a411f879f0986248434c8c25058600dc0c382b71b110b0e00791b9026508fe11f800f02661be438080a905861a8401b842b27a10b0e00783c9047e04cc37c87010e0a1c0c05486a7001a5b9c6be83fb1f324a8a11fc00f026602a411f875523720b0c2db86a12b6e50922dbc23f07920b0c09988b9001e1c0437c91b90e0a02a435387a30eaa22f4b738c2b07fa4a8c7cc95f911c60d8404986c68587003c09983c92372041c38087051172154caae83d9001e04cc37c870105860ff46158fc48aa710f42cc43c981521a640078133117246e408380372aba003c09986f90e020f6432c82c3aaee38ec2db423f801e04cc37c87010e0a1c0c45c80a9117a0b0c11f84c50aee003401b86ab020e178c2ef955d00aa23bc1ec805702560d9c03c933d074a35dc5d58bb707922ac45e78b6b17923b2459243c995022764512832f2d4e1b7211fc00f02661be438087050e0622e437180a9047e00d4350857b001a041c2cc907508790b0e00781330e021c1438180a90d2e1a64270823f847e343c1e48766847f08fc01b8767001a0afc0c3423fab7a0b0c0c3800c8267003c099823f0aa602a434d86a30d911b2e018800d062e1662364c9230f3e22f468286bfacb223aa2a9c00f117a02a411f879f039a154c2b3cd9f006d154e099800f047e1e7c49188bd0152073450c85530d5613746a186bf0eb200322a9c1cd2d5a0f1642d82ed1b1215243669666847f02a41e28159020a08fcb4d800f0266223434d88bd0aa61e6c45d83170da9154e0548133078a55040ac8105047e5a6c0a681570d461a6c00788bd0aa634f418b800d0a4a159c24887390e6a41e446c931307424bd423887d51f4d159e44688bd0ed250fc24e83a1096e3f44a3b867f0c6211c4096823101a9154e05483c50d4604cc0078159111a1a6c3408567098a154a2b3c0a9078a1a6c351954502b2041411f969b02ae1a045bf8567001a0c5c02a805717222eac5e78e21148a3b2a2b3c5252bfe12722a9cb9117562f3c5ea8bb70ffe433a11fc0a9078a1a8c099800f0aa600cc00584e1047d154e05483c50d46054c007803102b204142cc831702662234019869b1d8a3f5c70d910c878b003c0548133078a416c2a986c90f36159c01b905b0f3615ec7db970f10751b2645e81cd14321aac26e96388aa7003c82d88bd0d32154c3cd8567006d154e34c8d431ae21a642a996ac878b04cc054800f117a0f1444684290856193401b95bd1b7215dc92c81cc878b003c7c083c48d8f440497143c5801e3bbc00788bd015207346a1803703a2061c27381330d8e24941e284770d9223a21e2c1330cae) (ReplayFast.packedGroup 6 0x34ae7ab94cd16fe2edc22089d9150234ac0538b2506fa06f46c391cf18d934ae4ec8a471612414c032860f1a553f3e5bf8a4715021cfc3728775001e31b45ce81bd0b3e2c940538b0900ca183c2df4f5787da0f6c5ea931116ad0d46220890114a62a341f689d91c5206bc1b4961b16121ea44358f5717220d4449684e886a322fc39f83ed06d2276458491a90f520834180832f00ae38a44f289010c4e0d445ce9435031250ec2e4901319e636fc13b8d2900f62b747e785511bca4e3c4e5841b0b5631027abca8d14a627943018f56ac371ea45448ab90c5622d445e8b912eca1cdc5e09617179e24b4902943b103e2f22b0bca89117a2f043d48ab9172222d40538c6717561984b0ad2c31739582e1068bcf0ffe2edc3f586ad2aca565637d87e10fc609b4135826515760be461687370a7e12ec25c9477004e003418b95952d2d478e5e0877d167e077c1b583011206510c57189e523c6564ab04c1d3271d564e59f8bc103be4e3a8d9ca211a924b0a8a7c62705853b960ce904e953f06f43c487ff23a10d4658486610b92127c32f8bd50caa2eac6c7861506a220d446c8bcf1792163cbb28e97125a2b8c5728a251d6e3ca45e0939f0742453c59243518b9212e46c78b0928c609dc32f8bd50caa388c0069593116a22e437c86fb11d223bc5e49577153e041c8f480550822117403d835116d63b9459f4a9f86ce2f045848bab16ae185418183e71d0a3eec5728ae715d2018475b8a7512963ca45e7892316d605b47e38a9f0d7a1054b3e91b2ab2717246c794630cbe2f54b04873716ae06bc0e49593164947e62d8862b23f235e2b04c5c906ae12e4a3187370516388c14b9602abf313242668bf8abeb4f343078afa972b2e545cf93d78b3e4f5aaecc36f06021e2c98655d3922e571648983fd1e65570e183893307d62552406d1c3060a2034adbc6f5146d569645e87a311d5562e38087a30789033e93181f929161e8c06794a0ab133514294558396fe44042df557b848e091417781ceaaf31be46898be70862318aab4c8b9093955662a786769c6b38d446655558b3e16745c0555383ee0ba4123554b95c6291ca785547973a50d42d68a36aa470e1c1838059066115be2b7857b0dc108965b58b09167e2c9445e88bf1782584c5c888ad0449546617b82b705760f3aa87c6ad1722405c8ff55078b3e2e7254eca491932289c5378503153a1af2651c1bd1506328c02f8067241153ce1d292629c4b38942f454ed9862498c0074e25813200da618c39b074253b4054967116d62cfc5bf83a516122d5c1ed8c311c4a2e42a76c21116fe0e6c59f8301074a2c241d08b6b06ce2e742cf94f317560b0c5ea943507da36f4ba889d529da272aa79cb7f0b3e2d344744e25967e0c045b58b0916fe22fc0548b5707b636f44ea8c071c0a01ec67e8e24a9db22fc1cd8b3f074a0e841b388e9115a229c1808b7f161201945b58b4d1756245c5ea83ed1f752d361808b6b16122dfc356816d1be2123c3058bd52ba232845268c99122a1a1c65a894b14de2f3c85b90f91bd22d327abc77b1ead37ee45e8dfaa9af197c05454a98d5a172c80b8e88a90330342df527188ce2c244f28a091f8d491e45b88b92c1546461f682db24e211328c1c37f07da292a7d4d371164d3b5eb8b94a8853f1be47d4427997a62f3c14f82791dae29745ea5123a202491c5c84137826e04d41a04ed78d02460a14fcbd317aa196432f8bcf053e2eac5bf8e61159629fca668120992746445eec2550f9d0a7e3c28bb684f32f4c5e7829f04f22f545ee877917812f765ee86972bb12f763868681125e197c5f58df317923c445ee94ed107e233ca2c8ad115a62dfc59f8b6b1756543475b8c4314ea42247b29122853f2f4c13c8bcf17aa2f6c71e829f0d2e197c5db868117822cfc5b5950d1722384cba68c9306ea2b24a888c071a923b5a14fc65f1c7a2f045bf8bc9176e5dbc5d54279979e2f54a4094d717a653cc32f879304f21a5c34c869b0e7e37cc5bf8b3f2ce22f245b58b572a1a2e4401b837506122344920829f15921bd43798c07067e0d046f6c1eb010e37b213ccdf30cbe1c3439f8bdd1e222dfc59f967116d62eac5ab90cd15962b2456a8d0113e2301c4a58278a9e72f4c386873f29db37cc7888bdd119e2b2c5648ad51a0227c4603894b167e59c45b58b5704f309e419f54d7a9022fac361892ea9032f4ca409579299b2dfca55c4af176d520632f8bd4a8932b2c927544193860952a17c65b01d2503e0e48c66a81b1fec3fe8958a7ff183474d53bb835e4eea8a0c2db03b645042284c938e92324caf453fd916a42529fcc1792e010cf6209836906794fce50b85d88dab1b5472953e39052227a9eec6f90f321d8a1dbc30307b60eda9eac49f0b81456eb25915aa7a3326468097870b754cb6423932ca2b72dc45ac915b15e943a60d790e8a767067410553a787e2242a9bcc6e70f0a4bc288cc9590de644629b4c36f26d14c1e4ac895512724c1c04391b0a5ab0a2c13844d589aa4b52438c2d90fe621c29b4c30124814cb60f3937892ef210c4bb530983f21552983c9611266021c96e427987b6376482a827907714b563449174a54712bcab052678956258a5e5cbb3179649763c58bb097671e445d95259955221327d5cfab18cd491e34592469daf134c26a8ed7188e)) (q (ReplayFast.packedGroup 6 0x24842584c538d3e18842f44a2fa792030a36ec1df099a21143a74437a75a596c92d4073a3d24f4c1e840498c3a22fc02485c90a9612fc0048491202202940ab85e48093187421b8681290633cc02494cb00e6124401184be886f10dc4ee8a750c3a22fc47783a116d62eac58486151cad10de026861d117e23bc1b383a100ae027a119c9d9013f2dac59f936f17a9013630e88bf1aea1b7448c8917046623bc55c839b013e10dc338865f121e013445c87030e0a4cd42e495ad2b3e33cc26f86a91a2228ba026c61d117e22ec62981cd0d52055ca9584dd097e172402694ca98a71874a418cf309ba014425f94ca945f2f3c5b58bab16122cfc5ab816d0c2a163c5178dda8aa717ac2f281571be910de11986dd013e1be479a890d26f5027e30e88bf046623bc1cd8ab90dba245c48c843718a612e473191bb00f63cd4487890d0392388c39b9735001a22e404f8d832aba154a6c1cb6b17562c2459f8b5702da376c6788e0498a708cc36e8f35121a360a21bc233157222fc30e88ef07360f8e30e8d4b1bf6398a119c6dd122e24646ba861d0f52238c3d18edd07c6026c8958e651cc615dc6c9865f1aae1aa4737843704660d6a1f1cf350ede245c30e88bf18a617ac2f2809501321a0473c8bcf17562edc1f18bc09cf3197c010882120061aa42b9963d1f9d0f8e372858f17925d343f6886f15622adc5408a8d14ea3f841f1874898a70094057876f122e1314997911d00da518402b890d1eae314c71e8bcf17562edc5e08bc90b1e5d343a487ed1cf1314eac68c532af9158e18a85629eaf197c262876f122e24642e58f569f9f0c64b724f579e222f3c5b58bab176e2f045ab8b9d2ce22cfc37283db11fa0da419789db13aa34046218c071396281c3a48e05008a42ec422902a9dbb1e8c30e8d4b0f523b74a41867122393b7630e87a90cbe1e8c24f86dd122e35d445f86811fb619c448684bf17de2f3c5d58bb717822c245e484eb0fda29c45408ef29cc7187445f8e628dbb187445f84e911da1b743d487a30736352c6fd8e63a33233ca6fdcdf50066055c69494829beb02940048671097d35d63d5891509d1352e45f85c9299601240048cf32cf217aa695c0850bfe4aa2635cb0906da0c0419b870d13b226d45408b25074e0eb40de84411caa0cb41988b7f00ae016408d8c6b179e1e24695891917aa1ffc73190a69a57446c3c481bd207e2f541f887ff214e1c7c256920898d7248c6c38d050022352c5e04823866e2edc676882317a61e2caee482386022edc5ea8a8d13b2208c071937f06d20fb45e0832d0dca1dd40d781bd164a559c3d58b911c22264c0e9824105e2518a071c33710462a9c3158bb7151a2dac0718bcf26fe4b3c4918bc11aea380c14384cf1721038e5ea8bb70ffe1e1c5b5830110462a9c3158a8d13b22a040718d2b17821b946a68ce518d63bcc9968e0d164a06bc0db849f094637d44928bab0b1e01b42e48057065e4eb41f98b5712aa3ddc4998879155e332caa3890328c6550c4a2800d22aa1c24b5488bf03a638424a2c895128a542a036c62b00d937d6553862b1be9038e5ea8bb70ffe1e1c5b5830110462a9c3158a8d15020dac592926317821b946728c6b1de64cb470681b706520c9c24f84a301c637d60368df481c72dac492890b17562b94573858f1d6e21bc43c884505ba3ddc4e6893312c2038c0af811c9beb2f545db8a8110462a9c3159263178233940d786e50f0e2a3436e9765050e22d45c88e11240a34fc0e98bc9107a264c56b94632a165bb40554993973a50d44c94823954e2edc4ec8a81074a0e8c1ce8b2516d62cfc0de8e2907b20fb45ea8df5122636ac5e78f352236208c5e44df593b22edc1d28b2507462dac0de839d167e38a41f68bd506ce0c0419880571b0e0844553862b136a2a0448a88e3122e2f3c5d5911b05b6163c5e4822103a6077c5e087010ed2398c2628d87154e289427c85fb172219c4a3084dd097d34ae45e8aa70c562edc4ec8a8126fe498c4768bcf0ca22c9400b81bd256e34ac5ea8919122e2dac6fa932500ae037c06d8673240137d62568df500ae4b641988335258a570a6fac62b01be036c09492009a572a040de89d90ffe429c38f849f115e37d41984aa7976e2dfc5538d2b17a5358e40093749a5718346b14aa7a99a2dfc5db8a471a562a9c6fd81bd164a1eac2dd8b7f2202167c5ce94ed0c4a5bcc5844dfb948e2edc5bf94cd1a562a9c76e89d9150231b43b78d870eea2c945e085bb116244042cf8b9d015253b45ab862516123954199836707ce37ec5ea4edd915a16ea553cd2b299a2edc5e7865115022dfc5238edd219631b44008803115a5ccc55385be9dbb291c54081b7037e3b7438e88ad2e6616fc8108aa69dbb291cb704d2b950234ac7ab86511dba2f527abcb7f0c1e2c243038bab2b9217c45db89d9122e4f841438f5716d534ae5bf860f1612181c5d594cd176e34ac7e78b6b17821e7c7034edd96fe183c58485f1299a2edc5e78edd0ffe2f0485394f316494f8645f891720860a1c9068b3f16d64f845924f5799da2edc5bf84412c362f4ca668a8107da0f6c5ea8b5701523d5c5ce8bcf0b3e373c5e496210c0e2eacb1dd5d32c6b208c7995621948e16eab0dc78b0c1a59944694f5787b62d5c1f68bd5299a2dfc5238d2b2f0a2eac5ce86071bad) (q (ReplayFast.packedGroup 6 0x227c17891c887c32f540bb892b07c2204c40c87eb17a62eac5db96d91596332c7b48b9d1932518c5bf8e2d120514bea66953e87c305dc17a88530f42227c0fdc70128161f820bbcbd302ee246c0fd970d167e249c5b58bd50f420f843f5881310322edc40b8ae319da1e2caf443e190a608c636b889e83f7249c48d889105e2214c38081fb004e15043f041fb85e20b34b868b3f16d60dd45ea87a110a61c04011823107c203dc3f0853d03a65c4c29783ed03f6104498b453dae264b7a1f0c2f1059a2dacb868b3f16ae3f54b38830907c2403462c8a0703a627c48a9971c84630bac166970d167e2dac1ba8bd50f421c0401b8d61172208c45ab900d141233b430088d084630bac01b8fb72e1a10f401187a110a61c04805902b0fc2148400680fb262d05deb868b3f0f42214c3808bd30a920bd417882eb16d60dd40bb80371ac2164c5c8853d113505de2a482f110a61e84118970d167e2f4c17a8b6b06ea1c040bb92df0eca230c5c897130fc214f63f5881517aa14f46768ae3102f03a4a1a89028a7b493c6fd4231902e165444d4177ae1a152417a82eb05e21e8411782311e662f4c59f8b6b02ee2f545f18acb199614f43f591ea8a7b332c5ea88530e021f84a1394351b7d05de429870102ee1f8444d853d2e2614bc30088c3172105de2f88f9d112605dc37090ed02ae50ec09680d52c1931668068cf11b0515263d0885317a622742a48c5910262edc3c5881517aa20643f588530e021fa4b89852f1186509c5c894350c023702b8ec8530e024b7cb8987e898b31e8442988a30b2622743f58f9d10262edc40a8bd518b200dc40c85492e1a2cfc38097212e3a4b7c3b288c329355c760bb878b17aa07ccb8e572190a61e8444e8f9d1146164c3f58813176e20545ea8c59006e05dc3c588190a925c3459f800b2e3b5c745b595e9159629fc66597211ba237eab90c8a717f937eea1d8b7e98b31e2c38081f726164b7c4618b9109c2180424b88cd18b22b2c1358ccb1bf55c76018826f2e2f51dc2168476ae27509ca14570d918a07e43d0919eacab2dfc5928b0925c60e0cb2a4c9780ca183c0de836b0602395464b90f6a7671eac315931f002a4ecc12357058dca1c345ce859f0b6253343038db7290e1fac7e99434a33b16c4a9f8a4723395c063cf88bd074623aa527d1011722293c21f56fd8c361792186ccd90a46049442e87011f6e2b0418688211075467e380919e9ce72e6c5c58b03174a2f342ff868302da23d473956f38012532ab76c19d040541060db800125b20cb408d9040add3431c3f456e591864c249ba81f917ce318c0aa83612dbb137487556d98f16597ab68c4b92995338e1cf8ce2ad97163ca2156c38b4a1c2a337d5c50cde335a7d7c795128e289c71b8faf09fd5b0649288f0ad6318144684fb18e6e1cd411585c30a963ec2b56c6fb10365aae39a96a78a96237ab1ad093122e5a1c1ec96351e225a5c4ee8ca72de55a8e31082c2ad2f36f47f38b28ad0f19bc3a15681897e1722b3ec035087959ee6ca8734ace700940108676948b2914728566f89d629165228f16acd31ffc7b4565d82da185435e565b84ca03a21fac331065a046c14283f4a707229c4558cb90e3e3774198811b050a4e0ab2cc01126752af647c8abca2cb206c37d916486772b2460381df06f22b4462187810e9622bc19f8d490675594e14a82faac6b58d4ae2564b8512090a650c59f19413566a8180651ab14b7e3d092de99b70c0c66d563f9e7a0c04ba04cb38f5632ca722c8bd0f3e14ba355c1df06d60c0404286ab1c8a4e3aa23c02104ca511a7dfc91d1f7d507e45a881f283d58f62d386f3146d5886325849cac3752b4bc555dd91da23bc3d5892cab8717942f586a30d4246ec01b8da72ab956362a585c89afb35f45da53b3a7660922aaad4352aee518caa3c70110a60b12a54c375219950f604c80950ace0032a12c8c30bc6055c50c5423839a28640ab952a943f1fcc50f4cfb895e1e3c305858f19f6373a9e9c8bd0df241341a7d43d0ed10d261a7834913e234042088dd907b60c0c0d783b9065e092c02b90c10e0a06b29bacbe709ba07e43ce88c30df232049849425001a0c4452094231b21397645f88c11c0e0614a998efb006639722fccb3f17222dfc5848b6b16ae17e4b894e939d2639829b7cbab0c2a1d1a996c8c107363f42803cb6b119e0fb48034ccf999e233a550d313025e1c1c5504bd9a62604bc383873b1543152c2498bd9004d218e491862b07460a1c9bf88f1259e2e445e0876f0f4a2c942678863176d20366658c9911ea167c94289030b760a1408d853912aa007c5508c990b3e16ec47a84a1193216ec29c9117101a24ca001c8f5000600f4b55918b0abb15742895325a3661a9a3a3c2db0ef6163c008816d0d7a29c453989b5144a3adc71b85010e8e0aca954c15701b9492e25c8d932a7630b4012867aa4133fb43545203a252381c45e87b0a4031ffc9014cbfa09a137437c879b197e067411583c8a33309441dc43dd87be0f726ebd4cd1bad45de5ab903f81522e72815c52f10a650a43f05003a8c6405a7e7c5a529513d5ea6685ba9e9f45dc27f4edd87aa0f3c0a892689cf310441e796709beb37d4aaa8b6c9caf12bc5da4c17895e305a6fdd37116ad37d6aaa8f4e9b0743ec80a4d75917a4f7442c924a8963) (ReplayFast.packedGroup 6 0x10b49cd4b79874602bc5718441164a1e542c7886b0d5a22fc3128ca517aa21bc1df87eb0ffe0b445db86fb16f22dfc7428b5727865abc925800c96f32b8c538858f0b62181c728800f0d7a2e7409c92850d0a04648a54b5fa4fe2daa59cc00f2a1d2cc6600948a948b2394618464197562dfc0548675148a24547e98641153b2dac5ce8bcf1612123c64c8a6f24b919065bf8047117e02a433a8a45122a3f4c10683a50c4a4f3c7e892630ede2edc5b58b9d179e2f04a66859f0ab73c5c303858f0dca2a0c6db81bf10022a72023c0a91fa6405c6fa95d1074a156c023864124c617c45bf87a3015219d45228df5202e243448a8bab167e2e445e7830116621b8c37c8b9d11f25334a434b319d9629c45408a471b9e531c7934641815219d452289150c822dfa067c3d5079e054421e4047815219d45229017122a3f4c460830f008e033c3208b79284a2dd2320d01717222f3c5d591ff1781156e0548675148a405c48a8fd30ab6230418780470c82033c59880a90cea291448a8bce819f0e940674b31a02e2f045c891ff175519065bc8b77284a562c5ba455b96fe2cfc0548b9d0152291433a89151756405c2ad8a6f20962e422adcb911fa62dac1d880a9148a19d448a8df517563264793849f0be65ccc88b8a35202e243c4868bcf17922cc41f4855b0c8203846e08b3901e6263c49f852d204219dc5db80210df630b259cd1231d0659aa2adc5f30a6212044aa8a2d0a26161c2ad8c9d27e12cc61b48c990b7a340418093d11c522edc0d787a92e69291605486751fa64ac45228b03078e54c45bf80a90cea3f4c9588a45160637d43d583c7074a5694aa28b3f173a2e445e083011b92295c5288bb7157a5ab45e44b0396fe483ca134a45a5623f4c0548b7f17262cc49078bab148a0e6c5948b2f27ae2bba522cbab01522cc49078b7f239222fc9588fd31eaa291457e8b9516bd29162578a4516722d74b378b64948b2c0c5228af8967301940b691f50b812cc65c98b7f25622ce45988b8307362e2cad28b9f14ae2e8259ccb39117a1e8cad288e9074a18c259ccb9316fe4ac40548b39172e2eec5c38b350b1e36cc5c58ba4967302a45c98b7f25622e0452b91ff174a2ce45c5c8c122152e065c08b2d17162304538910b148e3c5c5c24b9396fe4ac40548675291e2e6c9078df5241e2e8c5c94b8b9ca22e2a5d2cb85176247fc5d64ba39782543c5e74b9397262e845d28b830602133c52b877b27b62e7c8358ba29737523c5bf92b11fa602a433a95e923922eac19b9261066e0c0403297611786167c5ae8b97173605b492e858f0ef629c4686898313b22a3425780c32d2e2e5427783d918fa39b45cc4bc39ba629346538cb52d2e0f6448987eb2c1a2eec5e18db718fa2ec2b06cdd3193229bc728526195f62c0c57c859f1ca229c453a8a4724c23c5c57e906b8f5241aaaf4c337256254c6a988a4ea94329fc64c9766a91f02a4ad283a516fe4ac47e99427973a167cae8542596de2dc45b68df52a8a48947418dc8a5634ac45bf526195f22bbc57f926116014b86376830111f2357a5e1cb9b16722eec5e1926186024982958c6811fa602a433a901723922e745d5859f241e2c242478761993229bc5268cb513122eac5b58b09002a4ac403d92df078e2cfc8158fe7035e0f644898cf9025a04943b052df97562dac5e7925d8b1e59723b0c7eb117e1eac41288eb176e36dc5e0925d1ac24b7c11787611e414b7e121887f0ec9497645c80552371472645f85f1241a57d27e9c0a9173a2eac054867516fe246466a8fd30a9e0feca47842907422f048e49017167e22fc180925ca3932dfc8e4860b015e02a433a891919aa3f4c2a783fb291e10a41d08bc1167e0c0452788bf24bb5c147aa8bb6a3932c245bf80a90cea246466a8fd30a9e0fec1d08677025211ec17a8bc1050e405c5c892c314aa310c52b9769240a2f3a8cbc661001d454e1e8888b024a009a863d47707a1423e1fd83cea0570c04b49500d97822dac59f8b251e3e2d5a786cb1116e62dd437287770e3d370613696c49a8b1bbc8474755a94200c43aa4cf18386592cb204c598e0613745fad5b50d3a54aca1295b49767465c5c6860316091db601b82030ed9224e0e68a18847708ec582860f16f521963068bd2902f10b41e7417782ee2332154d4c325c20aa46874717846e11ea29ec765190221921f0c6370bd10aa60ac8f0c83371e8417a824082ef2ecc92e402382ee066c3f58813102a2edc5ea80231faa2fd40fd40238336204c5db802302ee2eac5e982a92db21e8442982f5114615fc40a8bd510323e743f58bab15962b4c6658a751ed22e7407f940b17aa3da45ce865328c61a04a8686b48553066c40a8bd50fd605dc4098bb716d607ec38b8aca83f72eacb6c8bd28337214c3d08023113605dc0fd40238f42214c38083e1102a1f8c3f082a9233e1d8c0f98497001a008c01296af218d008e3d083e1102a1c0442987e105521d8c6a2802302ee009c178819b113d008e011866528510aa638083e1102a214c3f0891d16d605dc5d5970d0f422f4c4618b912816227c15482cd05e214f40118d6b15aa252c4498125262e10f40198b6b1ad62b2c64c881718562edc976916a91272dac5ab96712c21205e6158673173a152678b8b7e8a7b0f8440a88530f4205dc38087e12816))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x6bc02b81ad21810d261b383488a670f1c8758d0d07262dac1cc8b0907362f4c1b38bb72e1a18643c588d3159614cc21a8b571be60d22299cbb7078e43ac686839916120e6c5e9861906ce1e2c4698ad512965c345e48393200e2f5400a870508222dac0fc87a118b61d9c6998243059a0bac21d93110a662eaa699c7a1039e47cc11a8025113a3cec44f891b09be165a686c1f90f423d0ca4581552716316c8dc87050ece0284049949b002a386c0e78244910f571c56f43c78f4223140fc87030ed213745c8876518b64c2c005970d176e34cc5b583c717a6180468643c78f4207e446287030eca316c5db800b1a6638fc21a8b572e1a0f1c98f839b11de2f54ae3888726e2368c57180150c562a9a71fcb6b0f4223140fc87030ed213745c8876518b64c2c005970d1b1a2c243018d0d178638fc1e3931f12424d8a686cbd30f1634326c6c399298934ce0fc87a105ea0e4cabd843103360054a2b8d889a1b2e445e486e708820e0480388d317aa2b246868b5711f6204640891009a1b0c3c79c8365029e166264ec00b0e0a413a63bc62712425d925e1c7ab177621ac057820d0b620f1c98f88c107362f544918921002a23bc5b58bab0be235e41f6816d17862edc63b8bc1099e32745048a7115c63f1c22982132cd634cc1528961139a4e4264ec7751b1931deb868da317920b346fb8c01a52a114a5e1d31f1242248c5b583c70f5623041cd88ef0c3a17c4057801517762f0c12488910b863c525e1cbab02da2f541f681c9035e2eac46090b516ae0c3c69e8bc9251a2b9c53a90030d6d2eee1c3836d06fe2f4c59f8b6b12464c7a1a8cbd517562e747b48e71244901b65ab870d0f7216c4bb2806d164a0d443f597691026236440f8bd5179e364c9b88795093e2b8c512943b175624b42c780e316121854857435180da0d445ea8bb18cbe2ec21a8c6fb0e6e06bc0368b2516ae16c41a88b0901c62dac1be90b486a32d5c1f386fb0e6e06bc0368b252eca0c0c1c1832d13b6251c01480b5924224945e78d4716d501b65ab86fb0b624cb459f80b50e6a1cdc25d81af0392009c3398bd52efa42d40368350816b2d5c38687b90fd65da440988d9103e2f545e7937115c62b9c5748a751296198405a435186da2c2205acb9d14a62f542d880b5117e22f44608b9117822cfc2d28351099e2dac79e80e3161102d65ea85b1151202d47e886271af218745d590171d9502d65848b5707360e8459f8b6b016a50ec5d54bb18df61cd439b931d15764bb42ba87e2862f08445db831717412e961088ba09747163c8f1431784222edc37d85b115120e6c1d08b09167e2dac8aa8d3d062e003425c96d10e6a189c6bc88d9175619845cf4ba18df6455469e9079062e12e40064b9f973a17fc7e74b9b99021da482795a327710cd6962833125b20cd418383eb1f452e5648b904291bb237452e8baa91bb2374b1183fb16ae40b4656882f173a1a0c2f9859f172a22d445e88c10a822f0459f854b099e3c0c39d86ed263a2f225cac8dd07f62d5c1819623205a2e7434185f30d5a172c2cf85b11232334c35f8bc12586294464c8a35157a16ec31f8bc9093e14148b248ddac462e7434186ad0b9616c448c8c7d179223746698b250d7e2f0437692c3099e1e0c52a95c1188644c4a158b3e8d7f1e6c35f8c8291bb31f445e89131782209446e4b938dca1bac0f54a33806659f243dc8bd14651f5649a84a718350eae40a8bd510a62054409885710aa00dc9898b950296054443f887d10f61f543f58b9f07562d5c1b18b3f17822edc9998b2507422e4c9b843ab902a204c42b87d510a621ec43e887f10aa00dc0a8814b0fa64c4c5ca8b9f06ce2f045db81590fd610b46e083d516d6082c17f865323e650d41f68a69164a2e6c5b58b3f07562ff4571882390462a9a5cfcbc1176e1b943f5847b06c637041ea820b116e23ac8f98bd3048248545924b9b874a00541214b9786123f2480a4b95972e2f045ca8bb6972f10d45ab4b958fd621f42188bd516d64af4592931f17a64dc43b9929297272b8c6768bb717a62f043b995de97031f8c2ba87e696f3217463b4b378726338219ec43324e5083e45f84df039a520a071cb7f0c56381c9ce83a317562f3c9cf88ef279e038c5c8406d96fe18ac480866b17565d94107844112460e8c5e7939f11de4f3c59b806d1721083e31597651b262cfc180866b025204b4386890116d624b41f683691b7e2b8c57489d913ca294c4a58e29035e585c59280170362035c06f807b0422564c39f8bc516ae59c4107833c81c72dfc4808441166e01b64608b3f116a17ec5e084cf0ef6163c4358a2514a62a3427c92c1240a127c5ce8bc900da518c071881f216254ec0e3800c966f2dfc1d180af17821dec5718ab114e211042c7886b1e522f245bc8b81172217ec9128ecb0d7a2e74345868902ba2cdc5db86fb1d0a2d5ca3183f72e12207cb154b378ef61b943ff890b1806046459b4b818c562b8c55888bf0cf22edcb3487ff173a240c4378fd5107a50dc8aa800d2a16518a5bccbc115623ca45e4890116fe0e8c571886b164a2e045bc93cf107a1ec4b058903286a4ae4b884b81802e2f045588f291792240431583a315c629c42c7886b0d5a2e442fd92251d961af45ce868102ba037c03895651d0a518c01295eb2a9e4ca446c95950062) (ReplayFast.packedGroup 6 0x1e7c3d5876f11be2edc5928bc12b9253340de86e515050d3622c88a308b20d343b08915162e1874336434d922a237c02a82f70ec2230443d861d207a1e7c6a588ed1cc60d346d588bb1e5a4cd243dc4590cd91d866d684428aa717942f5855302ae3e842e4466d972216945ce45f99c7a2e6451b444391be2edc02a879f178201543d589010bf219b45878b2903be0dac6c18b4108860bdcaba466d8bf22cfc02a87ab0f3e237c4808b25201a3c7c17b94cd2d4917e64f18a7f0dca01543b787ab0bf219b43b08b0b1e2206f417b8c6d165517e64f38c43128e278c53f86e5161e2ca40ef942b037a0dac2fc82228ec3278c6808a7f122a237c02a87ab27d219b45858ac71a9a0f644eb466d80aa1eac3b78b2513ce310c4a389e314fe1b940ef942b037a544c2fcc4ef228511965db8b5716d62c945e0902d19b5116602a879f0cbe003a17bc91523da36aa15cd07b12b102b6019803110d101563368465105a3cd461588df102a365c48a876100aa190417a931f015a481c2fc40ad922a4c7c3208df511be22f482b405591be119440a882d1b2e30ac3b08f350cda33e40968129024a4c4c41587eb122a01548858e3d202e37d415c82f711d202b45cc8a3713922854aa296ff2db6294461c8ca723961c7cb95965085ef38f480b8df5173a2f2447c8a3714a217c4b8189c918720bdcb668f0c85ef17c4b8340ad916e4c5ca8c955d01590ae617f8f112a3255741e880ad87aa1164216827111e2001c056909e80ab237c2328815105a365c6158761202e3cd46fa866d10fe33e40968125122a22f443d92832a8a2e0c17b82bb05720adc273876725ea1b8c45c8703236e13145cc80551c8201ec581960f0ba629644c480292e492c0e1398b0297070d9c6fa839708b20e8c4888f11176e2eac7ec8b7e96072db45c18af72192357a3b0c4650cda20b479a88df102a365c48a88bf11d623a43128761072e5a1422c891121811d8648a88bf11d218942f88465105a3cd461588df102a365c48a88df17562dfc5ce8b0911464b8c2478b030d021d82336c465105a3cd461588df102a365c48a866d11d623a42f89069240e19041cd96850bf22c0c3408b7f114653343b085ba8bf337d480b85f8a2a7049497a83d1035209c2834c465102a237c336891511d217c44168f35185641a487d510b88ca237c48a882d1e6a30ac81790fb91464b8a860cf111e3541ae80b8a4ea0d318947c1cb25176e2dfc5e48d871f052e66a3f8b4f11fa2e62451d50716fd19b648a9069114611944168f35185622fc46f88151b2e230445e8cf902520494989882b20d622fc45e88c1116e5bfc33688692aba59b2835cdf511be190482bd54520ad41a6232882d1e6a30ac45f8df511be20546cb88bd118233e40948125262620ac48a95450b2e19b432090568cdb22fc45e88c12dfe084423d8a33262e59b2232d069122a244c83580252d1219b4338854708c9415e5ab8bb716fe2f0459f902d06125c7a232c915117e22f446f905708ca0bd447885f121632c945db8b7f17821ddc37293d8a13f3ae43185057825e415a835d069122a244c0978027052622949d589152be12b1e5998ac7161541a648a8913025e23a483480270526229436895f0a0d32454475812f004a5a2433686710a8e119482bd54d0c82101246fc9150f4a209446f9057116a23ac489812f05261194013854b0a8e3c5411a954ca0af20943d289152d55237e41287a5122a229446f88250f4a245445288b511d21b446d0d6892be1237e6d088dea0970614493847aa02b153c9899152a00f0c3c238900705120f3a803c30f05f20adc1e75003a0063cca4d5c1851355400e20094129fa70bb4a7a4fcf939629f45218c6d06530ca42df41978de228dc0cb874c9d131c04993434f869e1d8a4a4c94924b902860b6837301412ace3418e889287489455989429ebf55f4a23857525d93d56aac89129e07245c1f7453382a214ca751c8bf1ebe23ac310892c9d3312dc0134b8981262e2271fd0172b81386e83489129a871be474c4d338df241e49e983c909b6568a4d0c1d31735250e3ca927e910f246466948118df6204c82b463d88ea11ec15d82f88a671bec40d8c7d025e009c14b8bd9213d0f1e37d87e7263a190455d43498e021e6caad973510361cd429f864122c5094e3d18ab882a315042a5916481433a8c92e409d8b9644043d0968516d643ec63b83db013a0e949bf409d97562dac2e59270809f1e845db88c52e1a07e45e486e7078e43ac686836707360e641c98bd316122dac0a8836500f60d248dc80a1013a2e4462d86050ece13140278b571be60c0c1ed8253102209ca027c1f90f420f1c87588c502a20d94b868d0d06ce0e6c1cc8b09069246e404e8c5b0ece02840278705284216621a4d0eb118a0d9403d8bd30ed21d942628c5b0146053c0ab8b910c0a49442d2894284e74fcc50a425397a6221c5ea4151878e43ac686839316d60e6c5e9839906ce2edcb868bc90dce07e446287a1082214cc3b4876519024c2c6a1883d1e7250740a88b571be60c0c1ed83491a66094c6ec832f035e015c86081ad04e600546784253898a2f2437389db13aa2a644f783bb0772094c12682510c7a250e7e18b9c8c7b250c2d5863b0c7a268407585370f8d34ce1ed83030822284c4e589f313aa0ee46ec832f0496)) (q (ReplayFast.packedGroup 6 0x7dc02e87670e06094c2704bb1801e12c4029825322192eb601989c123723c2c5f64b9996ea12c400788bd0152014c093885b18b62e0c8868b858c4a026495f4b83874a1e8c0fc80971b1a2cc4795905896eb014cb738b6f801e2d3e45e96848963003c45e81272d0a02a40078b4f024e1e8c45e805309624d8a5acc7a3073632c400a8b51a35a2d446d14b4f801e1e8c45e80a900a600545a7839b03f246b46d18c9d16a30a440e74b4f96fe2d5c5848bd5299a2e4413a8b3e96831884a764b15924a3352579c6a3138300240198de688db2ff41f6846d1cf5049eb738053824e198c3328c2b00aa197c00788bd01521e6c37c88310e6a388c45d8053039a44542488d9480a7014c24889c12229014eac4800d00a6194a093cb15024e196432f8af300aa003c3d18bcf29da2dfc5b58bab161253342f8959695e719645794b15824e196402a865f001e02a4b11891919aa2c523e8cbfb0019049e3328c2b00aa197c00788bd01522a743e8812716821e6c37c88310e6a36542489115039a27025a0cbc922025bdc59947d18cb2015432f800f01522a74ab282530f461f445a04127873a003c45e862504a6026c54d93cf002e049c3a99098969b2dac5d5905116492d065e48b5722022cfc1848b33979e19445db94cd2a352cbe1cd926296332f3c5bf8bc917562c245db8cfb16492c560148b4f16862bc45a48b51169633ec5864b1397922f3c5db91d516492c4645e8b0f91760684632434980160d22581c4e704852bce32f8aed81525592563c4dd1e112a7e9db8bc0953b2444abb94d71be52a461d295a494771aec7418e3093571e5416d87ed23ae446a48ac3d52aba09c2337cf3510624c3a023c1ab0cde011a488cbc911f22e7246fc9170cdd22665e78bd5176e181c778488f91d214cc3d8485586fa2ffc1f68a9f15c520ae5848cd5164a4b8c1c1879b190e31940d784588ec30b4493390ae8eab335497146a596122dac8818d191ba511665d58b7f173a2c2422c8b3e8bbf01946df8ae3148e177a2fccbd516fe2c24a2e8ae3148e01942efc60f0b7915f62be8c3515e515f61c1837f161d119647a96ca88b30c04650434d869a2f020d4c1ab117e015437d881b04561e6c0d4800f0a66238448b844387c6206c37d932f22ca46543f043e38bca17ac0ab8fdb0d5215cc3f041a984561e6c40d88bf00aa187469e8d4b0f361bec25c8e6300a2003418881a9014a1f9c3f18031294908ae40d81ab117e5a8c11583c71a7a309c5d843c78df6206c39a90672e6908ae37d881b0e6a5cd425c8493078d06ae0268b7f117e1ea4b518bab117e221c0d587a9157208aa1a6cb3f16fe2e7458488a325c22f221a4c6ff29d108ae026800f00aa2a720d5c1ab009a22fc3d496a30c8106ae37c88bf110e1ea455c804d00aa06ac826911317ce28ecaad95bd0bde08ac995800c84573b7c019911483571ea445f96a31756015402688bf0f525a8c55c86f909ba31940d781ab09be3afc00a875506ce0e6c5ab974f16b22d0c1ed915b1a063bfa0d5c04d0df21ea426e8c6529d6003426f8ab9117e5a8c0fc822b2b4a4a9c7e885df069222fc45d80531dd22dac59f972911462e745a68baa819b1434a3a405580aa1e7c5e08459035624542218b1707c61874313901700aa033481c8b9911be17c41a6879f1c7a2d5c22a8a1724e90bde57886151691033606682f68887033422182f785ee2dfa22ac3031429110e46f80550f561e7c1a68454835706ac221445588b211920d5c455035603341a6845900aa1e7c3d588df2bf636b45b98b6f16222cac5b686e5099e50ac5458a91142e4b0c5b8931121263c442fc445580aa1e7c5e043e3819a2dfa0d5c0cd00aa1e7c3d5876f11be06ac1f182f716222dd457a96cd1f4a0e0c008822313663404b2a43e380aa1e7c5e08f11035603341a6845900aa1eac3b786e507c62dbc5888af516865b347d28383002223f462843e383561b94788834d08b201543cf87ab0ede237c1f18455165e2c9c59688fd099e34bc4e4445580aa1e7c46f83e303561b94788834d08b21eac22a8b1516262bb458684cf0c06021447e827288ab01543cf88df07c606ac3728f11161217845c841ab819a01543cf87ab11be2c645d68b7316662bf41f186ab170903361a680550f56237c2d892e3035603343b080550f56005cafd83a31df618b4a998157135506ae02a879f0ec216c43d588df035657ecaa290b08357237c02a87ab069a4762066c761072e015448a81ab1226423446f8055069a2454066901f0f5647620d5c82b111e32b46b740cd88b216c43b09673072e245458b8055202e1a943188855158e033404b8fd3006e06ac22a882b111e32b423d41ab922a1d841cb8fd300aa1e7c58b85f1118216c41a684590f56237c488847508f232b444c888f0a8206ac2be8e3d17321394005820527f65c1cb6d4ac790aa1d841cb88c10b62116402a879f0f5624545638e1b08aa151c81382ed2b212b1e3b08915162e16c43188cf902fe01544478761072e23042d887ab002e2454a168f0508f511563b085b108b224544898e1b08aa3c3a42ac761122a2c5c02a85b10c621e7c2f8839711821eac46f8ac710f621547c14ac785920b1c7e980cd06b521ee01b80970862409a3b0c5b1069a01543d588df122a110c3b0901f25c51d862d8834d00aa) (ReplayFast.packedGroup 6 0x2dee58d8b6710360174703867496cf236433595651026236458d866b0882017440d87eb17aa0ec45b2d435179e2c945d18baa9637206c02e943511b2204c3f58b1b0bda2f3c5ea8b6b17fa2b9475b866b169917b6a1a8bcf16ca2f54a1a8bc1164a2cfc5b588a316fe1df41808baf08364a5c20c93ed00be21142f64b6597aa2c9459f8b6b06d246425a9d3cd2bea2dc2593cae900ae252ca8a815d08a52c867398b64960b1df477a8b6a95df405caa442bb88f60aec23a405d903e518c02e49ed918a42648ab800c80bb314440d9505020e55bc40f881d0fd6318c1c8805d17a22d4c5d38b7b160a0f9c1818df100ca47dc92d8b67171a0e0c1b68b2116764c0cabc937480bb1fac40d810707220174344cbd501f32d5c5bf8b09164a0e0c03293ac80bb1fac40d81072a0a204c62883910df6207c3cd88bd0d1255bc46c9249006e03e411a863129d622ec35182ff29b6194c632800d21d61f4c09481af00a201740ad81d3082227b45be8b3d160e5ae41b68cc093db240c57189d913da2dfc8158b0893db2c9c5778b2b07ce0cca11ad263046a320a1c8c3912a0a041cab246898a462174b748c808723318c628881b17aa207440f881b2606083405788132a0a041cab7863911b204443f586fb12062b8c5738a4713b229d45e78bd316ae2eac5bf94ed061a2a442f88b912a7e24b488b849f0882163c76587392e8a1af43458689035e26544cc914b18e2262c4f6839101ea1074a6a4c6390362f54a828eb31036318c3f581072ade240c5718ced269d318e4098bce98a3206c4099505020e23646288661179e2f043f5877917aa2d5c5d58b7f07ce3a4a628c81f28c6003c5e949df8b3a17dc6a9924e820f207c08394630151041e40f80e917a6204c083868113bd30d640d8bd4820f236407f8107025e37023aec8d117a5041e46c80ff196e309c40f881b020e0034989812d0eb9041e2918653024a041c0138517001930062fb859d1d56493a5f6c8b10c1216f25d8c42907f6244c2a7847508e604a414a8026975b1e34a0a47d1916a22e41b081a725310aee15d949c86f30de45688ac90676310c6038d49289650ac04488ad115e17748888f9112c9024e04b80930fa12e6604d839d002e43fa5c1c8bf0746061477d92a91cb92d4604d8e6287c719ec2a0854f0fc2533c1f1421586021b941b5877704292ca60ef836b0eee42921abc37106ad2bce8f68a9f8ce61d0a06dc35f01ba036cb8580710315290618081bd21e9280e3cd902f0def22f4641976b0f361be43158d330dee2e6a419c8bd26c10d5e1f683011cf9025604a91b8847f18941d188bd11de21849cf8ca505522e14a1b8eef2c72530c11f90e52c425a741ab961b1065278668f832c90c346e43a980952a55178e00584dd27a50c4e9d48dbe855322f41ce862521aa2a6c26f831302b20aa445c933c862721842f142a98c4a2a6c26f90d502b24cf4631831106260aa22f1d4c30bc629024e0c4af0f1e36d2186c8bf0c4a19e40078b85045e0c34924803685f7013417d44e18caa003a258c7ab07424b3c49182f5276600d4790422f80e612c4117876f00a619545d58e3b153a08cc4818ae51d6e2f245e78ed5178108be2588073045e014c17d8053086f2e445d58e3b17922a7c5e742fb8c3a22fc27488ef046b0e84496423380a62f52045cbc9176e2f5432896f51bed01ce2588b7500e6005430e87a3117a022c1d0809d03f222f43d184b100e618745ba801501160e8404e81d32d0a014c1198249035e2f245848bb717aa194459f91f906da4d144f0938e846712c4039861d117a1e8c5ba801501160e8404e81d300a65a1471d82cd0c4e2f3c5848651167e2eac8fc8e1506da5adc9c7409d993a55ea045c4b116ea01cc00a86270c3a1e8c45e8053153a027464e85cf086e2f5411988e5011608d412182cd16d62c245d584e107da05b460042e398b61d9a11ac235039f47cc0e780252be1022e00a808b048606bc71d8bd512062b8c5408bc9176e19449a2408b81160bec01a82bd1a36139a045ca0305c60a4c29e88b91cf2022a119c7a3117a5694119892c8b9f1e8c1cd8b50813b01cc2588b7503a607e404e8437aec22bbc1bf8b288467091c1228c9d05e2073a04ecb3f00a62a745ea84e123f24e32045cb6b17aa2eac1f6927080e712c43d188bd00a6498c47483a100e6027404586551259022e42d88590115027603984b10f4622f4474926307360e841b38b7500a62a741178bd5125a216462d809d04661da45c1904e8467074c1198681086e13865b595c717f910de5848b91167e2eac2ff85ce846707cc11983639382194cad994ca846704145d6422f8caa12c2081c36302b5022e8dc80370caa2bcc04540738f4612c404e8073006a07dc68d805c813b498c1cd8b750f461954024407389621e8c45e88e924c60e6c1d0836700a62dd454e865517aa24b411788b90e06022c21e80730cba12fa039c5c900ae439c039945d04662b8a045d1b90e0a22e437180530f4622f44749263074224b41cd8bd5153a040c4e081590b323c440458b57013a2e42117c3670eca1d8c0f9822f086e00cc2708b83ab465bca21bc0372a3e073426d800d1e7648b43f592f31e22172402b843696eb18aca7944b196ea12c41d2800f0f4602a45cc8bed17622e0c689843b11723d0a5f6c7a3006a))) (q (q (ReplayFast.packedGroup 6 0x2d5c21485cc97bb0fb4373816d17e62ff45718ae515d22a044ec91d11532252c38e9453036e3f1c9c88453139a273c15289bd12661f542408ddf17b93aae490862711e13a4e59f8ba58c5623041ce95ab11de1eac5b58fe9176e2a7431588c1073a23bc3b78ba516493a462d2868f0106175a743c8c70d3e479273ec54b26690ac63a682b10e9139ee9a089069cf318741ce8d4a80931eacab3804897e316943008bf09ce756746044d979186365a444c17d124e22242ca97168eb717ec3ad4e678f4207e43b34d0f98b6343c3b3475b8b4a1d6c2e94e5d913a3ee44344e4f931e04fa720c2f32875386e4938c5b2566316c01b82ed11392cc618595b691270e645984095918654ac2f28099012a224a6fac4dd09be230ca1e4b3181362cc4b6e948a9be30bd444f4de7893e3fb26dac2f3004d053e6da814f000d36d6b3a814f02152f8e2fb8be29b5722d48244d978c36137c2f24a7992aa358c0df87228083010453c494f895e1e2c30688ad1bba37440de81bf036e422c4a789550a6e170428180650025360e3ce80e49ae323346668f929acb188c54d436f86de357e1f98cce9ab31b9453f8ccb146e3394190890499c706144938ce29aa70fb49424d3787365b92699c1af13c134be02e89ed1dae1cda696c3972d810f163d183c523c20c4400a85ce9a3f3e4442842c38c5a0b0a68dc60726451afe45e89230d7d346631392809a0749746508a7293db1c044f64cc58c4e331267dd0af1a5a13aa66dc603194133063ca8ef499631e6caad4ca18712004437c89471f5e41b46a34c9d8b7e4f2405f4aff8c4a2bfa639c7a518e5318ead38e6298a318ac9ce4c4b9d064b0a3bbc6831d0e4b0a244c7770dca29fc70692b70911303e30184cf0b4a288c52885d918ea020c99d448994fe340424492bb2352303a601c62b11dd2e968ed8bfc974706dc5b091c2973322a49be4b8d8aca0a9c4b041bb8f0e200c0dd90ca8007167c47a86430c7e000c079802b0a252dee3c596d918963f825b3c80307d206fc8e78c0496cb0e045f28ccd17fd203664c880d24752d8645488ad1162426a3ead1090e3e1c740db87d496bb4dc489293728f971f2c3e7884310825a7a5adc309127224d44b2950923310b96333943b0d861b141724b478c464352517ca2f0b791d863078760968b1dcc7bf4b2d86e24502590c5fb1ccd223e02a888e960b57249ec4aff85522e62366c3010d99177645785dc947717fc51d4af98c22356257bc77b18051b263bd86c895df1e149564177919605da559c37d232120e619b8d828fb31e146b845598c1a15623e6d5552add13562f984d48ed717fc3e6474786223592365c1010d950cf67488c2681f70c3c19e4077a0b6014a006c0fb00190146028800c807300e40064009801201da085c0090215001e003810a814b001c052473387121d1a395d35525091a26308964e8ab3167c2558eac88d71a3c04490bc88bf017440d88130fd61bec15b80a108d615645ea94350f52117c70391e10d1206bc39c849f2b922dfc5b5954b17f91a26a1a8313967e2dac18083690625117ea1a845f12051566a1a9017179e2f545bf890315ce29d47288baa88d7206c5ea881b00ba028423582b70fd61ea455c943512062b8c5238b7f173a2c242478baa88d70adc3d480a11036204c663862118623a8a17bcc271a79028615b87a911b2204c050866b05f5028615b85b10f52207c40d8813014218ac1d2943b11e224b40718bd48143236433582b700ba206c40987eb01424cb42f88bd5179e405c5d58b9d1ed22b9c53a8e4e8143206c02e8bd5202e02842f887eb173a3da45718a53172219b479140a1856e00543d488d91b261ccc05083a111e25de4124846b08c23d8403640a19756204c40d805d164223646c984b9056e1ea43f580a1184e34f4496949281431cacb4182f7165a2bdc5ad8b450826028217bc6890bfe15640b682f710723ea22accb610ab22d7217bc20905ed1a2657f8af90ab3133c34190ce85ef2d1c17b8af10b4a2aca17cc31700d90ade08f881b00ba50d446c811110261fac5e78bd517822e7415b88a316fe0be42f8890315c6291c91d8065161218943168aee85f32e745ea8bc1179e50d44818ae315ce291c53a82f91756543c728848f0d02435458442f997aa240c574894b15ca3adc5e78bc1164a1df435690c316d62c141f6929706fa0b6c8c88559108e177ca6c8452856f206c409805d11b21fac15b872f1b2616c417c8bce856f16c440d8813179e230402e87eb056e23bc17cc62706a235e215bcb2510262f3c1b3839d072e2e945848b6b00da189c9b7411f823e206c02e87eb286a2f545e08b25167e0c041b58903223e30ca0bac0650c1e48ea08fcb1b0882206c02e88130fd6047c0148b6517a9047e08f876b16ce104458d88d910361fac49281830d12207c40e88130df651dc7b0847720f20be491f82b70a7e1fa208fc76b16ce104458d805d103e236440e881b10261fac37d872f0d1251dc08f81832aa20be415b92f4823f51dc5a98b7b2aa2047c0ba83d12106309c13587d9006e55a426c906a96f72d4c17c923f056e00d401883cf0fd21aa46d38d3720d51dae409801708222c6c40f88d9103a05fc1d18b7b0ed62e3423a812b234255925c6c9252ac91dae1d1947708e218f417c82b711ae23841e9876b2a29) (ReplayFast.packedGroup 6 0x321645e81ab0df241345928765098a074c30a87950022163c587c501190a38da0fecbc91d5222f426b883d158e2f3c15483a5161e014cb518bab16d62c944d58bb70df241343b284df197e07f401893a3117507f6354803719e607f4b7d4b0f8c4a0e947548a9d0ea62c3c4968c829df71e5416b88071c2938d66c280d68aa70f6ca4244d79c6a014c5e78e4d0f461e6c26b8553172a19a487d455389ae2f245e78e4d0f362edc37387ed0f462c9471a8053173a1dbc5d589c116fe3bec58485531af257f45b582db12913bee31595fd148326ac5b54553979e2c9488d8a8514ea489226bcbcf1c9a1e6c5db87a3164a38d43b784d70aa6287602988a3167e2f243738bcf0fda2a7452045538cd238d226bcb3f17922f3c726879b176e1b9c3f687a3164a22f471a8053173a1dbc54e8bab13822dfc77d858f164a187488d89ab150a2dac63f95fb1612154c0088615206911fe008858f1d2e2b8c5738a2514ea1404857922509d611fc50e84d69df719b45204ef1953a1d4a50ec68714393bbe30a87329d532f3c726d74d178138d65e48bcf2e9a2f043cd8bb70f462c945ea876f1dee2b8c540841e8bc71e6c2f14dff8c3a189454e8b7f161256fc59f890315c627641f38fe69abb1e6c8234d3796fe167c2dd8a49144e2c24592915f179d33f642987e296b334dc5ac4cf18e1a232c7ff877300462f02504c70d29551ebe300877f1c6a3722263c09b1d0e44ac90f90d283131e0455e8ea882ef18340bb40258c3a2404263861d117e17a40128e6319061e6c45f81891259009630e88bf0bd2364c39781890cf600942a7950118591cbe30e879b1a95131e26385c91b264e04ad644c780f622fc25c95a724be131c3d4872f1202282449644c7917e12e4ad3925f120224b425c88bf287606243d79482890b21bc43c827b054e3dda059c4c7090a46bc05984fe82c702fc060806102c60332654c4cf0c064012629c1d1280e227a5dec4b90e752e8634285810d6920be012882f27952c3e3129281029d245614f879914b6309a42ac7390e7a1bfc37e883510520fe40068914814b071c37f8015014a00cc694879b273e1cdc1d38295292e07cc67847af898a50d400a88bf2822569c02887af17aa2dac5e78bc11b7e1dec69e8ae317922a3473647af917e1e6c37c939f21c6139c1d381f70392090a03ac08b0c4201d436186670cd633cca419189223a17223a9cbd516d62edc5e78855164901d604580750ea6199c587475380ea404c34f869d006e22fc31084e90ede23b4045839b0f62199c33586690ea6172424f9335226e217c3d74753a7024ed4acf407580ea18848904075811601d445f862109d2022c6a58d930ea613749da8fdd11752c3e31088bf202617ac34f89f39f425ce4b40488f96d62c94a538bc084cf2f3c0c9d43517aa2edc5e094cd0dca36ea045cbcf0c4222fc0a781930ede022c48b927d10c219a445f8621122e23b41b3920f172a099c5b58bb7164a06f45bf8aa713e6223c8658a87196a4f8456783d916ae5a1c32c95c5266e58e426e854f2b6a127434e852a911f2cfc1808b6b0fd6200c40095d316ae59c41ed8e4d0cb2229c37586e929be2e72045c193029e099c5e7808b0f462c3c5d08b3f06022f545b58bb717820fb41b487ff09c22ff492d8ae300ae2a04553888f1de5138627094349743188445f8e87168e1a740a34b0f97aa053c0c9826701161e8c31088bf241a1dbcb418b0f167e1b0c5a34b85954e2b8a587cb572ade2f3c1818b6b176e2f0465483690ffe1b94571925b15022a9c02b871d111f127ca304267924a0a1a045c193029e1ec41548bcf011659c45ea8b6b176e4804592408b8c42053c0c987b110c22f545e788bf16d62edc59283ed037a215404594352c722e14b2d961a832722fcb518bd50c42053c66388bf2d4623bc8f08bcf1572064c5db83b116d62c9487883ed037a022c62c82078e0258e20c9c367179e2d5cb388bd52d06064c6ff9370829f2f3c31088bf0cf2053c66396a311d2478410386f917ea316426f888f286a2c3c361943b0bd20264b7d81c704ce2dac592967115662f52587c14f117e188433c91e1040e1be462c8b0f0791279e0d088ba911f19540748d951ff9081e45f96a3198e598c27082070bda1faca2886fb2861081e5d09450829f22fc3108679002e1e6c1038917124a238c447807b0136279c504865516364c4ca728bbd029e50ec2089671188b0a3c1e94a098f3622fc5ea89e70caa50d4b31945116d62cfc37d82f707da4fa418084b91a661cea4f3c79b17aa003ca1a8b6b164a0fb49f48907223e564a447cd5d0bd1081e3cd88bf0c4219e400b8287111e33f42f48c530bd6540434e932f09c600dc36290430f36035c096810b001219a4a1d966304ba279c58d8207177a10441e949e78f3655f4a28488f850e2f3c45f86210cf21dbc3cd904300f623b444788df06ce1ab40578b3f17aa2dac5e08b252b260fb444182db13c6279c4f2841b083234046218a09013e1b742298961022e4d32447c8bf0c42598c334888f18893ba642395e29daf0b24b124ca98ffe4d4222ac6e5095e32a422a4ed5a0ca2e6a749c62121852fce3d18d128b9b2cfc4609685176e2c945e48b3f04021e7c71e95ab0c3a1dbc1cb8e9317822c245c884cf083e0e0c53e8a8718de32d43a68ad903a6)) (q (ReplayFast.packedGroup 6 0x16c45e48bcf153a2edc3f686e70ea22c245ca8b3f06022cca3a8c60f182d0b0e2d888a3173a2f245e78047153a1d545c8875111be0b0c45e8bc12dee1bb43bd96c28587237c5ab84690eaa2e445b5891711d60b0c1b396f716120f6c5254755917e5a8a3a8cbc9176e2f3c2d894cd2b92373c5428ca729e111a648b85b117922f3c02384691c0e331c5c888dd176e1fb43aa89aa88d3245c2d88bc9179e011c3b78751176e1fb42348b910f7e1e8c4d5d3f717811efe5db8b25143a2e549714469953a22fc3108e9311da2cfc1d084688ea323743cd87a917222f0454e8e931979135e3768e6b1ca62e447498b3e86a72f245e780a58fde2a74481404786a62a7441e84d7179e3aa40528bc91086210402387bf13561d445b549378caa2e723a8cb910fde240445e8f8507da0c041b48ae324b627949328bf7126e19544c986e30de61bd43b2893503a61d4249bd10116fe24dc50949ab814a0d4c3df833717923aa445e84d7107a2a7466289250602440445e8b330df24134669876516323b5401a95a28f7f0d4c75488bd09ae2cfc3df8397124a23aa3dfc353008e2f240528ea9179e135c41e8a9d16d62cfc4808f8515c62b945b58b91117a1efc3138985165e2c243a98cdb16491efe45e95c9154e4c248f08b2519422c22023c0a506a62e4475488bd09ae20f41198bd50cda0b0c48b914f002a1d540238b3f14064b8c37c904d17362c640ff849107911d565bf88dd0ea9011e1a98b6b014a2e4426b8ea9117a2f541618b09010a0cdc48b88eb06ce453c5bf82330cda2f2454e83a70602375459983db008e2d5a2e9ca7524b90d4e1a98ea9117a135c5b58bab0f7e28a459285d3130a2c240088389179e2c943ca80a5172217ec2c78bc91d5222f426b883d13562edc37c904d173613140e98b0e930b0e7460145d3979e28a459287950f7e2eac0528b910bf6163c1a98b6b17923aa445e84d7107a2cfc4c28b090c5623a449689ab00a62edc33690170df241345cd84c5163244ec2e9498586e22f3c3ca82db175602945c885fb0b1e05b4008808514ce0304029898517aa3adcadf8e1494531efc5d580a5179e163c1a98b6b1d52135c41e8b75002a2c240b68a03167e299c0298a2894cf2e4433690171475280e45e91ad17e607e41cd8da311720d7414892a08f7f2eac0528b910bf62f3c2c78ea9107a2dfc3df8053173a405c9128db314e22edc5298ebb20991efe3df8353014a3aa4b738235125a280c31847bf97560d4c5e480a51d522f3c26b8a9d164a1efc0298a672dcd1efe592879522022e445ce9017244a29bc5398a351d6e18fc3df8b4c94cf2e442fd8b6b117a24b46818a0316110d4e0528ea9179e135c41e8a9d08820d4caa28a6717922eac5bf8b251722210c4208b530b1e1e5446e86f9209a2f54bbd84c51d2e288c5378ae30a02394435e8a4700221a2c917914a96a7299c26b8ea906a62c9445e8d772dce2edc6448a1c94cf0d4c75488bd09ae0e8495396e71d5222f426b83a1254e02941a99545220211045e7883d153a1be4984939f167e2f245d58b7f17222f5431888431082163c74b977b015e2b8c5288a6f148e448c35e973322950d4e75488bd09ae1b0c1a983a116124a9c514cbd52b7e2f3c0528b911d5222f441e8a9d06a208bc9848555167e074c042830106da0d0c75e89e286a7135c75488bd0d8602945e7883d06a61be48268765098a074c5338367072e28a258cc739033a41e2514cbab16122c945c88b3f0b1e18543ca8011010a4e3c514850094cf135c75488bd107a1b0c1a9904d098a2f3c54e92a7273e2f542f88bab16122c94adf858f0f2a00442808ebd14451b0e1d18c0286a70d4c592447f97225cbc59f4353976e3aa445e84d708fe32241a9447f814a2a741a98053167e19b4234c30116250d4e5e78bd5037a2a745e486e71c85029675488bd0e7e2f3c26b8a9d014a0d4c3618367072e0e8c1d08d7714ce2c64274861d123211a45e48bb717562f545848b251c76210c4208ebd0c2a2bac2c7801108fe288c5ab8b9d0a021314ae14b1994ce029436183a306a60e8458c4a679d52029436183a309ae0e5c1d08353117a33145db8b0916fe2cfc64b8b248d87135c75488bd1986029495396e706a7029426b835307464f3a1a9c83d09ae3aa40528353209a131466386f9117a2b1c5e786c319860e845d58b09164a18542c78795002214045118ccb1ff2573a361c83d09ae3aa40528353198e172c5e78b5317922eac5ea8b0916fe210c420858f1d2e2b8c5738a4714ea394435e813912b6299c247869486a722f437c876512324a9c2748cbe814b3aa445e8bcf09ae02941a9939f279e17c431086c303562dac5d58b091a062c92361cea9014a0d4c9cf8621125a20ca1a9c0a509ae3aa445e88ef19865b9c02986250c422f3c26b8bc916d62c245db8eff175507f630e8e7d0b91029664281fd17923aa445e84d7107a2b1c5e78bd5161239c43108ef109d201d437c904d0eca1b0c67983531e0a1954a1d8025014a1722782d5ad033a171c6c04ef189ae3aa445e883d1de21be465f87649de32f3c26b8bc9190a07f45848e710c4230c47784e7197aa3a5c73892de990b20f426b8ea903fa22f4b51805317920d9c5e78b6b16122eac6428bb71dff1fb437386510c2a26ac59282fb16fe228c60bc065182d) (ReplayFast.packedGroup 6 0x52f41e74053815250d2023c301139500960128053014a2b8c5468a8117922f3c0848b2522362edc09380470f36034a023cbc9014a2b8c5408bcf02122c9488d8bb70f2a00945728eb7151a27640238bc1240a2e440b18b6b16be2eac46f808b16ae5bdc58483db1b7a0af20b1c109164a2f3c0528ae3151a2f245e0959b167e48145c881271502446c5db8025191257ec7498287032904260848025014a2b8c5408bc9179e2edc5538dcf02c504260128053014a2b8c5468bc9179e1ea40d58b91240a2f0445e80d381a6009402982c3229e2dfa012c0a515ca3adc5718a8d13b2291c5e48bcf008e2f543f78199004a2e441078b7f154e48145e091050df21e6c0ba82a116d60fb416b8a45273e18b4584837f02110b5e5c583ef167e0c0482942a1924a334a0bac79b0df22e445928b9b02ea2c64703849f1d862c22107c1990c4e00945c880a515c62a345e48bcf240a2f0445e820f124a44a486188ed1906335459f8c6b176d083e0128b91179e2f240528ae3151a48145e081990c4e2f543f78ae51d6e294c4f289d9008e2dac0ba8b25165e2cfc180820f176e08bc3738992841f0fb459f8e2906022c945e088bd17224e7c1b386791612119c30191a9010a0d0c20c91af032249ea0bac2d7179d00960cc8bc9179e2f543f780a515ca3adc5718a8d008e05d403a808b002a083c1508025164a0b5e3ca82d6804b1be43cd88bf0caa00940f981c5160614f2150c17503322a745e480a515c6022c5848047151a01d41078b6b06fe2f541f680150c422f3c3f78ae5153227945e08d4b0ef630447318f4b111e092c03d82cd0f5219549968025167e1bfc0e294972c1206b2107c621117e24946638cd319061dbc59284d7178105d60cc8bd5014a053e571820f173a2dfc5238aa7029e05d4584420f96fe276400780a916ae5bdc1f38aa7029e1e6c663905283332f245e78bd50fde02945738a7515ca2a6475b8ae3148e011c54e8bab06a63ca42c786510f2a2f0443a8b25046a17c41078b7f222e39440cc862516b22c246ff848f22ed06665bf8bab172254fc80b93f1015206645ab82a1054a2d72107c047014a2b9475b8bc9179e2f543f783530ca21e545928bab1e522f0411a858f10ea0b3445e876f1b721be457189e505f6083c58480151c4e2cfc18091f906da0d0c0e98765209e090c74781c91fad11a6b038b3e86a72f3c70b8baa85af2f3c7178b6a82c719a40b14233a44a2e42069c0d302c5049e45e88bf178248145c840a5814a08cc09382bd8cd22dfa15dcf7d1cc502965e480a5179d08ce0938bc9179e058c052c0a517a9083e5e48b7517822f3c3f78a9d1e523af4557416397562dfc5e48bcf008e014c0b18bc10dda083c1198b25009a2e4433690170ef60aea119cbc917821bb40298bab179e011c3be8233172219b480b82bb899e17ec768423397821bb45e795fb16d62f043be820d0c562eac00b86d5167e2d448958e6f1b26355a107cbc902c62f04376805317562dfc5e780471612083c5928233032a0d4a119c047179e014c5e486ed1612083c5928b9d264a2eaa107c04d172219b480b9314832b2c241c1891917822dfc5c88d7909d257f459f959b15162a4c10a89eb176e564c397807b1cc5058e0298b9d17562dfc5e48bcf008e2a7445e820f0ede1e8c3cd8b25176e163c3f6823312320ecc584861500220aec54b8ab118be4c6c439850f0a1a0b4416b8383223606f45428a87130e31fc4dd81630a02088c03d84c5032a0af45c88d790bd50af6041807f17f10aee5928bcf1502446a119cbab179e083c3cd8bb70f462c945208bc8841f014c5d58bc9179e011c11982bb0cda0bec2748b2508d2083a15dcb6b17562f3c15d82fb16ea00545c890171612163c0b68a3b167e0e6c5018da3057a313a15dcbab179e2c9415d8469917a2614584835396d61e545af85d3156d0aee45e8bcf05760d4c107c8bd19862c945b583a71d4a2edc00b86f90bc6354410784692df624347118f3488d3187467986a9029a171c06b4353973a2eac5c88b6b12862c9215dc8e911d618ac1d34233917a014c54e8919190e1b0c66a84e911d22cfc5848b25172219b480b85f106023c8c5898a590df227ac5cd81d308fd049e5e48353024e08cc15d80d39792034c5e086ed0b62228c5d58bcf008e2f84a87877b117e06ac59284ed16d611a436a8b3e89db2a746448cbc81a716c45d588a317922f3c0238a9d117a034c5db86f90c0e13b40d58755164a2c246818b6b123232242f1882a89db2eac303858f0b62228c5ce8b91202e23749128b6b14e229bc5398a4714a628d475b94f11c4218fc321849f0956143408a8d5d0fd6385c43a84ed25ee04ec2ea47558df216c412982a90bc62c441e4463d893e3572069c0d317550aee5e78e9717a908ce5e48bcf1d2e08ca093c3530b620a1c0938bc906a60a1c5db86e7179e1fb45d58b9d057616c414387a317c10aee4e08b24850f1dbc5d585b1179e2a743cd87a91782575c0078b25114638fc2c78607197a11a448c8287072e2c2400883831ba601945248a4d145e289c4c48cb502ba140c05f96f9057618f424f807b10621f4439d4469917e2eac5928bcf16d62bfc7778b0886a716c41a9823317aa228c2348b6b05861d5446f879b0f525dc45ca8b090c1e2d5cb7b83db00ca46f4b0f47558ede)))) (q (q (q (ReplayFast.packedGroup 6 0x47f45b58a431932460c6378c0f115e0ac2045cb250c5a2c24008862122022e442f88b7f00da2f3c49088bd0f3e1b1c03283830df220cc5cd8b19093e32740428b3f069622ea036c1950da606544928b6b10d6009407c8bb7029e2f5437d8b250f2a02d4005806d01161fac15b881d2a0a22f43cd84bd286a2c6494b883d1d7d022e03680b500160654492886b004a03e45db814f0df6022c054831504da4c643f181270a7e15d46928d5d03433dcc433408b80da21ac01280f9176e1bec045879b033345fc6ae408badee21ac01280f9176e053cab78b5700da2dfc5ea8195124a2dac1f68b2506fa02d40c78bc1001e2e7445192850bf22acc7dd90b515c6022c20a841700be019c0dc8a4714a62e44ae48c7521a101b6435802501f22edc0a78bd5032a24945b583ed164a0df405a82db0df6068c15b8199035e2aec0ce81a1041e5bdcb31806d290a23044718ec0841f068498c87e30aea219c1648f730e825a6a0d1cbb70f360be49cf4199816a002c435802501f22edc37d90950e7612ec0cc826d024d066607c8bb710d6009437d873b0976065439b88e311ae1e6c84a80b5001624940a796630622049c13481a306ba0d840aa843a816b2c940ca892516d60b6c435802501f22edc0a78bd50df61e541f680b50fd60adc46c9505117a1e6c3359435079241e47a58491107a3c2205ac86b004a03e45db86fb029e0654592892516d60b6c1be80b5044a0a1c0458bd5002e083c02b8199286a2ebcb5d420f841e0fb41be82db156636fc2088ae91296114c0ae80df01ae238c1ce951d088a1cda143cbd5124a2dac1f6956f2dee0a1c39b88d711c636fc5938fba850f06bc398948523c259c2112c86b01f22edc05a808b172200940a78bd5032a24945b58b2506fa1bec3ca90791aba30b439d88d717820a5c14581af099e089485a8b56844b2f045b58bd5164a5bbc3f194351dda20f459f81df05861d3a05ac86b004a03e45db814f17aa06544928b6b07da2c941be82db0df62c241128c2d0e760a5c14581af016a26cc4a38d01187a282c1968b57089a0bfc6e54225961221ac01280f9176e053c5ea8195124a2dac1f686fb050e0b5c25c9541044a0bda16bcb7f01520194307872b17390a1e435802501f22edc0a78bd5032a24945b583ed164a0df4ab796f7050e2dfc0328fba850f127c5928011032a2494435802501f22edc0a78795097201b43cd88d70caa238c5e0966321d6318c94c8b910cda01ec26786031e9e17620cac86b004a03e45db814f17aa1bec5928795032a189c6418bc1056e0a1c5c884cf05ae430c821857d16120044301954116ae0edc24f84ff2b9a288a1dbd4c90e750b5e07c8bb7032a189c6418bc1050e2e44267886b004a0adc0a78bd50df62c943ca8017167e077c12b8b0906021954a1a866d2e621bbc37882bf16d6598c44184110836106416186dd0e9e2fdc41e89350fc21f8c805803904ca124c61642c3a4de2a2a15fcb3f0c4e2e0c15f4257967e2e443018257115a22c42f042bf87661aac584428781f22edc0ca862719062f044358025029e2f5459288bf011613844768367050e2cfc0ef8d4b060212e473182f700f62d5c1a183e71992278a143c627117e23b46418e790972455c631419590d6009407c8bb7029e2f545bf819516120a1c3108c83001e138445182bf2186177c5b542bf81f22edc14386211906003c5ce88bf11da0d9c4358025056e2f045bf81951612183c5928011029e2f5437d8795167e077c1808065238226dc6fc8b57035e01ec17b900f0e750a1e0ca886b004a03e45db814f22020a1c5b582bf2c260e9c41942bf97222dfc584860f10d6009437d8b2511820afc3cd8b9b19422c64524849f1d850afe584910116fe2f5400794350bbd0a1e8808b9116fe0654584860f164a21ac01280f9176e053c5ea8287190e1e6c5e0800f099e2e7415ec39711820e0c8e091fd16ae290c6708d491df90a1e8808b7f032a2c24307886b004a03e45db86fb164a1e5412b8bc1117a1e6c5cd8ed516320afc29f818684af2e4459f8085099e077c79e844714b222bc4f5847e832b21ac01280f9176e053c00b862d0116410c641819507462e0c4764195967e2c945b5837110d62dfc5ea800f286a2f048808b910bda2ebc6df8805100e019c571895913ca1774234414f922e297c29940f990d600943dc8b250f2a005c35680f917aa245cb1d90932d0e2d5c5b583d905b606f41be8acf13b627546808c39128e301c4f78a07256e351c1108b09172a18b40458b3f2ce22e4470281d703b6112c03d808702ba035c499893d025626544e184052dbe09dc0898257076d03e63ff8287029e06545bf95ed10d6022c07c419590d60a1c480870d0ea6189c0a78b570e1a21ac59290c3240629ec575414f90d61ffc143870d032a22f40a78b91057a0b0a0cac3b112022c943ca886b17821ec416b86272a9e34b40ca42d78152064a161d40916fd0af631389010e1a1d4c49290c3240623b459f8c6b15c6240a0a7c70d10d601d43ff886b029e240a150c17d2e2d0a1e4808fd5041f50d40ccc655015106565928b6b06fa2f3c5db8bd50ea61ffc1f688ab14d105d65b58bcf17aa2c945db8753037a1ffc3c488a71b5e4f120b1c0552c760092093c7e30fce15d42934109a05a50d45ab891715e5034e7fd8866814b) (ReplayFast.packedGroup 6 0x1e0c014814f176e43c45e781bd0dca085443189b315162dac5948e0307da13bcb46414f80da240403180b516fe55945928bc103be0dac45f81a90366053c5b541b392022dfc31288bf01c6218c01280a10df60bdc25c8d932a760f8a0d4ca9d286a028437d82f721fa42520a7c301175e36fc02b8ae328c2279415d40b580c622fc0368bab164a16c430380b517aa053c38681a916d62bfc59f81b30152228ca1a81bb17820dc45d78dbf07da0c044f0806715c606c40dc8a4713b2284c7ac86ef2ec506ee05a85b1036602a4a1a81a916d62c9445f806315fe2cfc1b8814f17aa1e6c37c85e318ca06bc1f6830113c106ce0d48b6b164a22fc03185b115fe2cfc1b880b5029e2f545ab8cdd15c62794806879b0df2178ca648c64835301b403180b5029e16c41d18625273e003c33a414f964a361c5db85b100da2eac303814f1782003c37288a323e1053e5928d870b6201b405a94cd176e2f545d5860700c60aa459f814f173a228ca1a8f17148e2b8c92b91c506d6328a0a7c0a916ae2e1474240b580c601b42d88055004a189405a822b0f36003c08fc22b0f361bec40d8055117e110a05ac06d0b622eac30394cd016a16ec57688a2816b01545e7806d1756018c5db88bf0c4a292464c8a2714de3ac472884c50d021792031c06d17562c945848615016a2dfc031811f00aa01dc48c8bcf004a2e7429987950b1e2edca668f17193642ba08fc0b500da053c59f83011e362dfc5848065164a0ddc5ea8bab032a02a408f8b9d286a116424781af148e204457189030fd642b41a6419596ae55bc0ca411f804a02d4036814f167e0c0478d8b7f17562c2430a88bf01520bdc5ce85e31a6e127c01286fb164a2f3c3ca8b3f06ee00440368bab1782047c0ef873b041e06bc262822319ee26e403d8a75288a101a0a7c0b500c62dfc592814f299a44c401286fb17aa2c241c180652a822d5cab796f7032b0f9c7dd414f816a01b45ea806316fe2c9458480111756185445f814f13020e5c1c18065017e170403d8a4719c22b8c506414f993201942e04063816a01b45848b2516d6018c0368b2507122eac0b68b7f002218540a7898100ca030a031cb0916d60e245d5816d16fe004430a88bf179e00943ca858f032a06a45db94cd0e3642bc5118a2b144a29fc64c89891376252c55881bb00c6089406193471c6e351c3578b5f00760abc0d9856521a1065616d8795175618545ea873312922f043ff8bb70f36340a0a7c05517aa2dfc64c92aa816b2c94584801100da2eac30a861d016a053c6c5948300f61a040ca8b6b02da08944c1905c84d32eac69a8bce832b520c340861d00da2eac30a88bf162e0e5cad5891919862f3c0128bd50b1e06549cf8701176e55043ff956f0d7106560368bab179e163c01286810c2a1ec437d954122f22d5a0a7c0b50c3a2c94584801100da2eac30a88bf098a053c24f8491032a2f04731878300f613fc5118a2b199626241128b6b162e0e5cad58919198600945ea87b105ee2832112c16d071203020cac0b5029e1244875829f2ad5053e05a814f09ba43ac0ca8e890049065630e85c900ae2c94584801100da2eac30a8055032a2f543e68b6b0afa05b4061949f1b7d053e30e8d4a816b187405a814f1a95083e5928bc10f0600440368bab0c2a2f3c012858f056e140439d8a2b035e348205ac0b50e1a187410781a30049083e9cf8eeb074d053e05a84bb0972083c2628b250c3a22fc036814f0972127c58480111756185445f8bcf004a1e5417b81a909fe2d5c5ea91451445083e05a861d00da2eac5848615117e2c94a4185eb0d02055c7d085c9093e083c5e787950b1e33ea107c61d117e17aca4181571f42172425d9739029f0f0c47488ef12460e9a05ac61d117e02d40a794830bd6055c7d0958c829f02d45928d87176e2c2459f801100da2eac30a84c50a9619c432e8bd5286a2e740a78bcf032a0d5c5b541958c3a3bac6a5414f8b1e3b9cb3440b5816a03e630e88bf290617ac0ab89f2816b2c946c38b09167e0ddc30e801100da2eac30a88bf098a02d45e7858f0a0228845158a2718de26245398e0309ba12fc2e48057017e01ec2f4868109d502d62628b251b0e2edc59f861d016a0e9c7758bc11c06085454540b58c3a353c045d11d1a9501b6592806d179e022c68c8bc10f0601545ea8921002e31dc3d28bb7037a02d45c884cf01f22c248218b3f057e380c5b58a8b1a024f1207ccbcf1a322f045c884cf18ee1e945db86e5037a01545ea87830d5a004412b838323262dac1f68655173a053c196830509122a2c07c414f899e276c6808c4301f30ac460740b5964a01b45e7808b18ee1e945db81bd00aa2f5468c8bc10c4e248445f88ed06ce02d45848d4b0022127c4fb914303be2a1c59f8cb515b2152c5ab93352a8102d604588bf00da2f3c68c8bc118ee1e945db86e5164a06f43c1862700aa2f5449083b320862dac59f83ed042a5a344d98a8b165213bc701408b80da2f3c490808b1a0a022c0368bcf12422f0405a80f9176e1e94bb240f9964a1e0c5bf86e5160902d600788a300da2f3c02a94351782022c4908b25117e31cc5db94cd25c606f4372914314fa410c023c047167d022e5bf806d0d5a2c942f886210c5a2e448808b0901162f04007878304ae2e745e7805517aa133c3c18011057a)) (q (ReplayFast.packedGroup 6 0x95cab28a7d1182455caa08c6f0e0e3454a7f803920bd06ee59281bd01b62c241c1801100c601b445e87010f3e22ec8cf82ff03a6088c4d88c0708fe0c3cab241b9898a133c7228bc083532f541c18011175617ec5e7858f0ffe2bac1a88b57035231fc35385030a022f0424f84c50e0222547fc41a98ffe06f41c18a8515ce2adc4ee92b70e3e429c77d91ab115e1bac25689590662016449c4175975601549778bcf16d6351c2e989b882af2c945db81bd1b0e036c584806d1756018c0ba815716d6469c9f74157964a01b45d5806301b62c245db8d8702ea24041c18b9102ae2f3c2c787ff15d60d445ab81a921e21ec4460839711dd06a63808c5728c6309ca21883d2a1505d60de838300222e442fd88a7115623dc0ea89811366281c5118aaf044e088c4b882a303a6047c5b58157179e163c3ff86a71c2e14045e0883d098a443a0abceeb2b56095c5e0411f87da08947e38083010a27fa06dc063164a036c59f811f06d6055c02a8bd502ea1e3c0de886316d64f144ed8c4306ae229c3e68bc103be38420bac06d01b62cfc08f8b2506d6018c0ab805517aa0c045db87a518a22dac1f68175153a2f240dc81a90dc61be45e0878303be0b0c70841b9967e0c041b58bab172217ec3f5883517fa04443308ae315ce405c33689d913ca294c2348a75096641bc93286f521024c1a0d4cbd51a661cda0bac11f02ae2edc3d28c5116d6036c59f8b2500c601545ea862b1722068c37d881310222f040d78abb0f06077c26781b92789055e03680db167e047c592836b0c56018c5d58b910bf62f3c01287950b1e06ec5b582db02ea2f040ab81df099e06a45db86fb047e2c6c5ea822b11061cec84a8419093e405c59084f8847f2edc37d87b900da2eac579976904565cd474088d709720bda115cb2516d60b6c3ca81af157608843f189b5107a2ac45af417583762dac0128bcf00da036c59f811f164a18ac0318b9117561c040d1870d02ea00a45ab865f173a3cd44a1883d288d06ee0128bcf00da036c08f806317224bbc5ea9565076206ec5db954f0ffe1c041a88c57184e149410a865d28c64c4c570826510ba217c1e69213006d0856abe94628377036c08f85b1179e00949778bd500da2cfc592836b00c655941d8821504560e8c3ca83010c562e449cf8bc1056e077c26786fb05ee12e40dd422b917a235c07190f0842b009403680db167e047c592836b00c64bbcab283b117aa2eac5e7858f0f2a0c043158b910bf65d941d988b5117a2f0487882b703be133c0dd849f1b1e13e48d98b9c8377172439d8057035e2aec19881b98fc62a3c4ed411f96fe018c06d8b3f00da2eac5c88b2503722dac1b8811f179e00942c78133041e06ec5db94cd1b662e740548b571e4e290c5248c99180e289c5378e191d621744728420f97562f3c099910116fe2f5449680530dee226208fc06300da2eac02a80df0f3e2f5445e811f00a64fba0dcc06300da2eac0cc89232e02037a0ccd10116fe2e445d58bcf004a163c10a8bd500a6226437d81330f365dec5378e51202e02a402e8198826706e45bf40db80c601b45d580db16fe04cc1078bcf045606e2107c923041d08ae8808b7f17222eac5e780250b1e1c0410a8bd500a622643cd977b14de394480b80a91a5d014e0298fd4842b237403b8bb71b662e72107cb91175644c42978a431a925c040a7cbc1001e5852099cb6b01b62dfc031806d1756053c5e7813303732ce45e0413380da2eac06d8b6b029e0094031839d172217ec592813317aa06e40ddc79b078d06e606d8b6b029e2c940368bab00c62e445e7858f16fe2edca668db31e4e2e7452680a9196a06ce5678b5682672eac5e7858f0f2a2dac5bf8901125a20cc5db94cd0ffe3e1c099414f9182018c0368bab00aa2f5406f879f07da047c571952f250a40fa08fc06300da291c553953f0df2127c58c8b9a81bf01545ea886b16fe2e442fd8bc1001e2e74961880d14a1036e1ce88c1002e01b43158985023e037c02a87a517aa2e94ab2830f1f9a036ca3c87092a81037e036811f16d623044c2876f207a2eac0318b910bf62c945e78025125a163c16d890101be2f043d88c35099e197c37d8b9d202e4b0c5568a55107a289c3f184f91576127c74040df804a1c0406f411fa07a01b44918025023e1c0405a411fa07a248c46089850f6240f449180250df6037e03680b5aa825592031c01700da22fc0318625016a2dfc06f903d055226145a8839d1cca39bc04d90d51b2605343e885771aae138c15686a91246002ca689463004a1ec440f926c81bf2cfc00b8063016a2dfc312806d164a053c5ea80552bf62f3c0128b6b0f2a0b6c06f8bc103522edc32f811e8353077c1b581bd042a1d120abcb6b16ae0f6c81940df964a57ec5b58055179e0b6c0128b3f06020dac312806d034606f406f8b572ce2154a06fc7012bf6189445f8af32c72455426e94831a760d3c0ab88e3111a1db406f92cd00e220820a7c063016a2dfc5928b3f06d6189445f806d175624040a781a916d60e8c3618863273e1dbc4308bcf004a2edc3ff8aeb16ae08fcb1c8b9d09ba1194a418d3b107a055c6349208835301b4ab2814f00c606a437c85e32c7106a61f6844112022cfc5db817510461e7c5718a5b1bee081c5e4414f80c602d45bf8b25167e0dac312806d1782) (ReplayFast.packedGroup 6 0x2f4c5e78beb1036297c63e96ad0df62e745bf88a307b230a43b796650c12433429685410a963ab486b8e4915962b443f08e8100ce340451a8eb7107a06bc1df8cb9065a0b641828222827b2eac49783b116d62f4c5e787b9027a2edc5f5866f173a24445bf88a32cca182486690d71c922b2c5648067193228d42dd822506460fa484889cb0dea088c49d85311c9d08963c8866f16fe2eac3048beb11462dacb3290cd159632642dd849f15aa252c5688eb7146a392403390d70f7224445ce83b1044a30a4296825504461bd418292f084ab0b643f98e14847f22e417f8c3e844b2a546808beb0cde228c3dc8911173a2dac5d589131eaa1fac4188125044a22e417f832d157a06bc5e087390f3a2d32112c7b907a255741ea841104e2092c226844f031e0b4c16c8165019a1f2a09ecb6b179e1b9c3f687850f720e0446792fb1c3a2b2c5688ad315aa2a5475b894b027a08944888a09214508963c28381119e2b2437383b1139608942d685a30457428c5ce422587024bec3738785119e2b244e5848315aa252c5698a7515a23adc5658a950fda38740db81bf242a24f44e189d3044a08ac1f5816b08a6184c1699276844b298c2988224827b06dc0df86e70fda0ec445582ff06020c1c1928321027a08ac53184a70a62210c49e94410f9d04f637387ed076205ac2278453023a104416980e1027a0f5c213824b14021f2c3e4855f005d08ae373895d12b2270c49c8481263608963e7884304a9088e49f8959131e24e4240813e843f50d4b0c4219918a5a2cb3f835e8237046408d80c284032c940318b5717a60e1485a41bb9b0a17220d4c00b0e12049a0bac1c928c5055ea1a80a92add047e07d94ba81b759a44be8ae2816b55bc29280838cba510c41e8ae080db01540128bcf196204ca031cb2501b62c24008806d1756018c5c885fb0706020c5bf91010d8e019405a8b6b02da28ba05ad10116fe2e445d58dd3148635240a786bf0331020e59280db16120e0c008806d1756018c5c885fb016a2a740128bc900aa2f540418bb71b0e3fa40de841f14fa2a145438c07130e26ec65a8227059a047c49185cd010a0c0461b80c1065a104483f4083816a009402a8a9d164a036c584806d00c62e443d2808302ae1fac08f892322625d9459f86ab178222f437c8b9b0b862c6208fcbd5164a0e0c0088bab0bf62dac0b683ed17fa2b8c5738ae9130629d44a5821329822afc1528029023d020e05a80250f4a01545ea8bc9153a2c9406d8b09070600440368bab00c62e442fd89b3136226e44a38ccb180e261c53a8a0b02ea44c45b5816d07da2ff41128f930426530455f87fb0ffa020c152896282af02d401287a500aa2f545e48a9d164a036c5848383002201b45d58063172217ec0ab8ae9152628ac0d48bc1117a1be47718d5d173642b424f84b903a606740d784fb0396087c13b82912be23cec4918d751f262dac0988bfd059e4efa0d4c0250f4a2f240088b910f06133c73582570a0213fc41e91310afe127c5b5889f1e2a0b349dd4157816a00943d2805517aa2c9406d8b09070600440368bab00c62e442fd8989196a27ac4a5817522622dac0b683ed02ae530455f82a503522f043c1802912e2047a0d4c38302da53041f68abf054a00442fd86f91aba080424f821909f631c408f4175964a036c584838300c62e4459f86ab010a0c045e08343117a1be44d04157944231bc65a80b5004a01545ea8b2501b62c241c18157117a357485681af18e22f145ab415792962624012805517aa2f2459280db161200440368bab00c62e442fd8bc10f06095c73594fd005244c4424811f16d502d659280db16120e0c008806d1756018c5c885fb02ae02d45ea805525de206c5e78b6b037605b451589891376252c0618d47065640da05ac1570df62c9406d8b0907060044031806d03521fac0dd8a23145634044dd8175179e1e541008bc1016a095a100c8bd0f362e6c39b81d326a506ee06d8b0900da2eac0318b910bf62c941008bcf0f2a163c35381bb215d080637d8b2501b62c24008806d1756018c5c885fb0372088a0d4c90102ae1bec59280db161200440368bab00c62e442fd81a918fe08040dc881304472044bc88abb093e13fc3c18cfd178108065d585fb179e1e542c783510d4e42bc02e81bb8c7a2f020d4c90102ae1bec0318b9100da2eac5928ab713ba05d45e7879506a2385c02e883d0e5242520bac1570df62c9406d8b090706018c4098811035e2aec6388b570fc6214c5e095410f06095a0abcb2501b62c241c1801100c62e440368bb71b0e06f40ba8bd5035221ac0ab8a851372277495b822704464aec0e981bb1a9a2f0445e879f233d06ee1518809101625644ae89d305c20fb48d4928b1271055e0318b91164a01b406d8b09176e361c0de8175035206e45ea8157070600445d585fb130e31fc50b85010afe06ec3f582010d02405c35990b501860304a318b5700ae01ec8fc8265067a2cfc60a88c122ae39ca100c063172206e406d8b0900da2eac2fd9005167e230411587010f3e214c1008c530fc508ae0368bab00c62e442fd80db1612401459f88c117824b0cab285db173a4554aa0830f00f61c1c2e28e7283772c946c380db161200440318b9100da2eac2fd8bb718fe382c4b88a75130e06f40ba81a903720e0c0dd8bc11a9a))) (q (q (ReplayFast.packedGroup 6 0x1cd20f0c18f06a62f241d88639006e15441ab841108522cfc19f81e123be07944278de286af0f3c762827086a7041461d434d993216ec51b853922310d2e4b494b1006e10b4188cd1125d10b863d080e484f3161c34286b482bf057c0328b7e82bf2f4c59f837b11a22b246038acb193202bc37c811916fe24045d58e2117da16f45c888a3118609e445d815f00f646ec6d383431f8600cc01881d31dc10b665bf8bcf0032200c5e98785119a2b2c38694cd1ad208960db822480ff4f7c03f9746855726fc4ac80eb07ca0aaa0fdd02d16ad04e64a08a6b0d2900665e78251175604e42c7801882bf230c1f0401997a62f3c3c288cd15a23adc43782bf054e00645698a7508821af435a815f0aae0b6209ccbcf17a61e144668acb14fe1c745698a7515a23adc1288441175607ec00e853521523eb435e82bf0aae04e415382d9805e274c90a82dc83f72f4c5e78785119a2b2c53f8c0515a23adc1288441175606f42c7848482332f3c128811903f62b4475b8acb199629fc5ea87ff17a61e142208bab0c26163c16c82e129f24854706848485c3184c453935a85b30fcc48542d3ab3a5bec60442bb8b662cfa15bc42b2c921474af042399932332c7c988a92e6505d649f8139225904665e98bab0c262f3c9d88ad1144e163c3c8825112520adc5ea95bf0472127c28184f915a629d46218acb1a0232645db86fb100e20143f584410576396c35e8561027204644aa8959127e25844d3899b02de004405d80b9164a17045bf8175202e0b4c39b879d1782078c26481c12a4624ca169cd0119961bec0d78a0d06620c049b68b3e82eb1bec0ba909485772f3c1288929056e2f54adf8239093e2eac5e993b11596332c3098791176e1bec3f5821f212a0aec5bf92af120d0aee0d78bd5056e56fc5d58bcf17a64ec45658ccb043e2edc12889290472184c5688a270b1e1e4424f850315a629d46808c99100e20143f584b909760b64169895118363e4c72d82bb0d790b660d78011164a07240e28027070e31c479b80fd16ae494c59f42d384a22f4c009820d2aca3cdcaf58b3e84732f5440388050fd62eac5e993b115a629d45688a27128e2b2c6658c990b1e184c3c88bb70df62f542208e5b0d7a057409c82bb120e0f6408c8959127e286c4cd816f05a62dfc3c887350e7606bc11c8b250022400428085610ec10b4e5db85b11f2a1cd439d8011164a08e611c871685771bec5ea88a91faa50d415d8b7f28c6425414b81c7838e5bba15dc139088216f408b893f133601940b742b797aa2f4c5e78bab05762e747b482b715c50aee5db82d305762f545e98bcf1756572c3c886130b1e490c72d86fb119a0afc39a8ad115a603946c18eb714ea1cfc59283530aae1af4168813910a10b4e02e95ca85873f2c59242bf919a323c43c42bd8e6a3ff441b42bb893e2f545e98bcf05762b8c48188a9057a3abc5bf42bd97aa2f3c5e9825105762b8c48195430df63da45ce805d12160f647ea8ab1097212ec613946b1ee610b43c88353006e20f4b87946285772eac15bcced27610aa61f68cce84a309445ea8b6b17a62f3c3c882a9176e0adc3f595bf0df62f4c5d58613119a2b2c6658bd5057606bc9de42bb97a62eac30988cd1596332c5ea83ed212a087a15bc2a9176e2f4c5d5861304a22f3c3c888cd1596332c5ea8b6b1ed22e74b3283ed1f0a2ff465c8bc9035e1bec02e909485532f4c5d5861304a22f3c3c888cd1596332c5ea8b6b0ffe47aa152c6872c01095e2c388410fb109464978bab027a55945e996652dee09445bf8b5716d62f3c89e8acb1a0237640d7825714be2a7c79683db065e015c5698a75050e197c96f8e5b1612187c80b42878b922a8425f4257979204f46f98bab125e55945e996652dee09445bf8b5716d60f6c5e78257176e1e145f292fb0dce45445658ad3093e28dc02b8a750cbe1724336861f25be2c2212bcbc9041a1c3432f8b9d04ae1be43ce8d810e6e127c3f58cd702221e442c793c1119e3a9c16982d915aa33b4420894b217603344cf92f684af2f241ed8bc11c9a1de4a2f947b15962b442d685ab1a023adc62188712abe4a2c498425593520702128c20d16ae2dac1ed8bd3179e16c4866923d15962b445848d011d6e310c6ec832f035e017c12a8bb704a22f043bc8257050e2f24726947b10e2422c7a6428798fa3a045ec8d9484af2edc0d786f1032230643a58bc92ed220f47408bef1b2909465ab8b6b07b62b2c680832f00be06bc56a894b21762b246038ad11d6e16c437c879d2d5a1cdc6f98bc90fd6094412b86f5032223ec41c910111262cfa12bcc07050e095a128cad5129633b41699289082a210c128896c850f24d4883848a84af1cfc10689ad17ee07ac2c38841107221d459f82cd073207e4120425596d62d5c5e990cd1596340485c8dd914fe18245e7878516ce06dc606822599325b847c3413d97a62f3c1128bb70f0a04f45e48bab125e59345798b7f0c12228c7568e6115963264b3285bd04aa22ac9e896eb07b2275ca194255925e04f45e4964d15e6228c5bf8bab17a618241128bcf176e1e147308acb193216f412b966516d6017c12a425795e6019c5bf4255ac9a2bcc4518bb70f0a2dfc5d586091d5a2e741d888cf159629fc64c8d01146a40847248b671746088a112c13d17922eac49783b116d6) (ReplayFast.packedGroup 6 0x19545ea8a0d1d2e0fdc5e48391038e4252004c07900c61be41b8818b01d2195432d8927030a3ff4179882918ce12a44528e1b02aa1b4400b8d950012035a0c5cd7f17aa018c1b88bd30df2012c5d5956501c62dfc76290cd1596332c0c590ad03c31fac02e95771205062e0318bd317562dfc8668acb1a02559418081af03960cb418a83d90696024a071d4630cc23ff441483f718ce12e4711828b2c05031e61383d480f31be43ce80790cbe518c330865516ea07246338118812755dc5e48bd517a62dfc5d5924d219a2d5c56581e119960f6494640798f3a1be4a948bd500f22f4c5bf860d01262f3c08c8e9b01d22f240e483912129024e03c809311861e741a486f92a522f545e98b7f004650bc6b0930b175600dc926809919762d5c26e959d184e10b42cc40938f3a1be4a948bd517a62dfc0258b912202024c0119577285e2eac866977b1595024e5e9860d17aa2f3c08c8eaf1d3603a424f8f81179101e63ce8e07157201e2025c2d300962cfcad8836d06d22f4c5848b6b0f52381c03b8ab917aa038c2d8807996de0662025c333025a0b4c1b3818b009601e437c8be70af2024c5b5966506fe2f4c58495e715120022049c1f917ce5b943ce82ad272a4b5c8c480c72b46554c04940798316012c199812d06ce0d7c9c9800f1ede01e45e9941d2cca4614156418b866604b416988b5118223145e98d8306be062c004967a80970ccc09682d306ce4c241af9393001e01e45e99665055a0b4c984835f001e2f4cb328367066604b49c9807906fa012a1afc2d307120ccc09694630b8e19540e4837b106a1cf203cc079001251e4875835e86fb0b4c1c48333025a1a642b6837b106a37c21bdc2d307120df41bd43898f5203921bec6630cba003c08c437b866604b4169802703920d6433f81190b8a4cb21acc13d19ae1cf2025c333006610a402582d3261204b41b386530156150429185690ae2009c1778fcb06b217bc9f1836b804a576a199c2d306ce0ccc02e836b17a6009441a91970df222f4419968510fa2dac5f98369167d0dae19987eb06ce5994ad883871612062c45a88b90dfa1bfca3c8c0906be523407080fd08222d5c66b94d517a9062e16988cb1b0656c4b32805d0a9e4c4c3f583672a5255dc0c580e928c60daa0c5c2d31196360ca94818b1ff90dae5bf8bd511962eac08c867f0c12240c17a812915c611c4676957906d62332199c2d306f642540e48c2b01d2518c5ea825317a6360c0c5873484a72dfc84a81c9038a06bc0078c2d0152127c5ab96f707ce28345718a4713b254fc199825316110dee1698367116a1be437d837b17a63f4400780250c562eec584437b8dfe1bf437c88b9116a0d9c46596652b620e1c0728b09171230241af836101fa0dec39e813d03150dee1698367039208a41168c2b01d2009c06a811908c65a22169c063164a0e145e9418b8a96363c4658367070e0e14b3295b116122c940c58b7f28c612e42e385c30cc219540e482ef21d60464120882918ce069caf893fd28f20d7c23194be8317363c24f88cb031603a494d81c905de2e4412095ef03f20daa0c5c5b10a96127c5ea81190cfe0bd4097812908e20ab42148b57233a231c04d86a12142365209ec13d0cbe5c6209ecd8f185620c4711865f16fe19645d5849f212a54a414b828b00c62c945e983851802559430488d117224db4b778acb167e2f2464c8301031604f41ea837b07a5062e5e9865f1b1e5c64a948b25070a559432f8b7f093e2eac5e986090b82019458480570b7644046c78c2b1062388c0c588b90dfa0b4a0c5cc2b07fa197c24f8b7f17562f4c30485bb220222c46c788311c464254a94936d05162c9459f818b088a0f541bdc411184e121c248943f1781062e32f849f16fe2eac5e986090b7644049b68b3f1b1e54a459288d11592301c2e080651612019c02b88b10cca04141bd8bcf1afe24540c5837c86f71e5c4688ad314ea2b246038ad11d6e539c2c78e5b0d7a25dc2ab8137229504f6ace84b901522f4c84a80ff096e009c0e48b25070a2dfc306879711a62b2c6808c991792127c0d783b106f62f3cadf87f117aa19642dd813d116211041fa437bab3a12e40548bd3212a03fc25b802703922c941c28b7f0c1a1e5c4698ac9180e2b2c64c8009020a127c1bd93111afe062c75685c1220201949b6891516120df65dc807b2b250deeace84b901522f4c592838516fe18343cb88d315a2310c5658c9915922f2407f84b7004e09dc24f8bd50ff60dec9b68915167e2f04ac78f650f8207621bdcb7f25d62e42088c11101fe3a64ace411197562f245ea87fb2b7e1ff4abb94630a962dfc33f8609025e04446e281e105fe0c3c6138b3f2b62124c866865315962b2456986811a02301c53a86b7205604dc8144377aaee02a435681e102310dc63cc80e483c32f540548bd316fe18244358dc516d60dc4565823903c10dc63048e61219a418cad88b2525b60dae3bf8bc083c32f540548bd316fe18246e28b6b1792326466591171206241c3fe8357069a078488083672b620e1c94e8b0886af0c8c5f641e181522f4c5bf8bd5219a2b246038bc91996240c3fe87fb12aa2a8c51689bd0c1237145b58fe90fd6326488b8a950d5a0d3445691010b42422c0c781e12aba10ac07f959d079e1bf412e8027096e146c24e84dd01ca)) (q (ReplayFast.packedGroup 6 0x2eac08c815f040205d437c86fb178255dc3bf8ccf07ce038c5ab420197aa2dfc30490cd1596332c5068ccb19322dfc5ea830f0402241c1ec823484032f5445495430b761bec9ac413d80f22f4c5ea8009009604f45d58119227a2b2c64c820111523f54aa1830f0df652c44b48037086a0414974969b0d02192c62695272a1a56145bf8b912a7e39244ef849f00ae131424e8c088403012c03c8bd517a604f45d5913d1596332c08c8009120e0f641009565061e08d61bb94b112d200dc21a8310840304f45e98b250f2e5594071c09302be518c711865d00f204645ea800900960aa407192530dfa56720afc07902322eac5e98bd5009620d40f0866115c6370c5bf413d964a01e45e98bd50096196c09e87eb00ba20d4abb8bcf1206333456d413d8caa2c945e9807917aa002409e8b572ade0f9c100809300f22f54025815f046908065bf8bd316d6458471c8dc4827b19545bf80e917a6024c03c80090096047c5e49577027a08045e08781058504f6004842900f2002408f957717a62f54025813d05521e045e0411f861e196c074933104ca193c291811f07ad0b0e5ea8bc92aee0444154892705e610a41fb918e85532f4c1548b6a827b19545bf80e917a6024c03c8bd50012012c37c813d179255dc1008411085210cc21a8b6b006e2acc6e28bcf0bee35845c84201918a1be41878bd317aa47a40828201006e0744a0083cf18b60f6411acbcf0f26333a100c8c50df232040ff959d09b61d8c42c93ff179d04f632d80e91f6e4b3499880370c9610d4974409380f22f54004804b01261e6c3cc879d17a62f3c08c8b2515b603a432d8acb19963a5c0f08a0d17920c3c99882651f6e4b343278037086a0f5a03cc0090cb201e404986f90f3a57dcab24079827a30aca5786650cb20d641a481c905160a5c45c86fd2c5e5592004cb3f00122f04049807917aa196432f8c2b0cca04f4a5783590692003c0e488b90dfa2f4c5928301090e5594208962c812703941c4806280f3002403c88b50dfe1bec0498063001e0094a31865d0caa2a240e482f1002a090c1058035058e165c9f1409380122f040258bd301261dfc46740939596012c0048bc100f21bec5e48111120222e459f820101d2518c04942019996240403c86fb2aee241c1ec81e1009600245e08bc902222f4c37f86fd11722cfc50683011b7e56748f483d52aba2dac2088f3f05123974243845d0585062e665815f081104465e98bcf19de3a5a03cc07900122f04088818b001e0094a31805d039242520c5cbcf1202012c5e9811917d203a456581c91996078484a4111979e24040258063164a2f4c08c8adb01d22b2c6658e9703c22f2484a8e23035e0a5cb77820080f30024088807917a504460318175001d01e603c815f02222dfc0ba80e32ac9044603c815f17562cfc48080091782012c2d88609249a43347628b571592352408894b112d200dc21692e90d02549c92a411192022eac8668acb199607849268b570c1216c44658bc92aee024c9468903062a062c39a832b0221057e02580e90caa195c49382f310522dfc44e88a51f721b6430688d11596332c50688892cce00da03cc86b120200240258b6b07da057c5bf800f17a608d403c8baa86971e0459240798cb600245e08b3f285e319c59281af00f1057e0048bc1167e19840ba8c6700c62c940d78bd300f31e0c79b4009967e012c37c800916d601e45e9815f17560944435879906922f5411a830107da2dfc33087cd1a66319a11acbd516d643345658d01046a027a1a4cc2b027a3ff211acccb0c1236620afcb3f001201e45e98b6b00961c3407486590caa09dc5ea8b7f02be2c941f683010c1a38cc3cb8dc5159635cc79b88a919323404980806703623d6475784a12ec5057e32a8b7f00122dac32c8b3f00f22f4c07481c917aa1be484a805d2aee18346e240798df2018c3d4807901d250bc0e480252a0a425203ccb6b00c61be43d4952917aa0fb418088bd00962eac03c815f02ea055c4f08253035e319443e8d8109223c220bad4630cc2503a0afc0630df21ea4a948bd52eca2a446cd8b7f0eb2518a03cc0630df21ea4a9488bd125a009411a883300ba3ec2004c6f9167e0c040af8d7f0f320ccc5e980090caa50bc5bf8079164900260af833317a635fc3cc800916121be402581752d2a2dfc032818a86672d3c031418b97562f545e990cd1c922b2c4548c9919964d5c2e0417582be1e6437c8b3f28c6198463381c90315057e0048b09167e0c045e7817502be197ca31811900c61ea41d080151d91057e59f830100122c245e7817517561be40258b7f00ca182c0e38c2b0cca04f466b840100ee52bc7fe815f1b065bbcab241c797aa0464054819482eb012c07486590caa2f540ba8bd3162a018a0bacb7f00ca1844a44923d1c922b2c1ec83e7115244046658b5711863a5c48193c317921facb77407997aa012c074892704ee0bcc414889d114a386c4298889179255dc5ab83e70c1a5d645658c991996340488b890918e242e41a687fb212d002659f807900c62f4c59280af0602110437c804b00122f3c3c995df15962b445648ad31996340475b8c0714ea071c5d581192aca197c6158665027a335c20094af16fe09dc84a96ef0c1206bc5e48e690b1e0cc44bb86bd00ce04dc8a58175108245620e3c0e90cb2) (ReplayFast.packedGroup 6 0x37a0c6cb3f060224040298b7f17561ea445f8ab91612366c032836d2d0a00940e386fb173a116491d81af148e1cdc57187eb0a31057e4808b7f0be22eac3d4839b02be4f3cb728b09001e019445185bd0d4a291c8988ae3004a0d54506415f971623045d5815f125a037c37c8be72612579c24b887d09223a320afd1310331051e16493b2827b20a4a1d411f8c32322a088d04b02074c4c7dc40f98f4e4c82071c7a705ea0e4c12440b58f5602ae61888f0813f12ecaf840938e0233f2047d2cf0f560e8417a862b26d5022e3d0932081071c041e2407989064372039c91f2071012e0048bb717821b940248bd300962eac08c865f16fe182416c404b97822f3c0248bd30cb219545ea8b7f0c1a00245db87ff16fe1b940248bd30ee6459c466404980122edc031804b167e01245e780730cbe518c32a8bd517561ffc03c862b074a2dd45e086e50ee2022c5408a25151a3bcc672849f035e172402b8b8f16d60bbc0418b911c22074c2c785fb099e538a041c00900c60124117807300f218ac32f8bcf176e2dd45e08bd50ffe022c5408ef3093e2a343b886e528c625140dd87090caa2eac17d88bf22aa02acab7858f0c96020a045c009176e01245e7806300e601e45ba8bc10ee218ac32f8bd50ffe19545d5946304ee08bc5388ab115c647ac506826501162e4445f91551c2e20f4a85808f0375022e5e08bab179e018c106858f0bf602d203cc049179e00245db80730cbe2f543ff86551756518c13b865d00c6012c59f820d161201e45e086e50ee2022c2208093013e2e4205ac6b510de21e43458847171a538204fc58f0d92133c4238845219e1a2c4b089cd05ba38545588aaf14a6332c81d8f3c8127018c004804b009201cca31865d0caa01e45db8bcf17821dc43728b09175608bc45f861d1da603e430a858f0d021a8488e86b509c629c4546894481172edc5e78bc10ee22c245d58bd50b622cfc5b580931af22e4404580f8812705b41b987ff04ee17fc04291eb171e383c3668ae315ca01842c3858d0836279475b941880f32c240248bcf00122edc039865f17aa1ffc32a8bab00c61e8c17d8b910bfe01e45b5816d0b1e383a03cc00900c60124117870100e622f445d87a31612197c5ea946300962cfc1d082ef002a0924a4b81af05320a5c1b690b52dde2d5a039c049179e012c59f806300122edc5bf800f01521e8c5ab94ed00e62c2403c807717aa055c0498d1b1755024e5bf8621299a09d45c8407980e6018c00787a329da02a45ab8b7f00922f3c0258009176e59c403c86590c422f540ab95ec80f32dfc6838baa80e7018c00787a329da17c40548b57001201241178701117a2dfc5e7804b167e2edc186862d17222eaca6686510b1e3c9c5218a491932301c75b8a2714de3ac426287690ec6074c41e81990d7a0efc5b58449107101260258b3f00c6002402a87ab17aa01245bf80a929da2d5c039862d0c4a53348ce407380aa2f5405496f716fe2c24032836d0329012603187ab00960024a3186610caa0124039885306662dd445e8819217e1c04560970f15ae542c0c685b711760b14327803700a2040a024c009176e2f04372804b00c6518c17886550cba01545ea87ab167e01243ba8b9100f222d445b8211012618ac628882316d62b8c1b48ef7141a2f241628265107a3b7469f82871516015c680809e81272e44584801506da021412381d32742384203cc04b0caa018c004804917222eaca31805517aa21ac59f820d2d0a2dac03c8367074a2c24104808502da1b345ab8411012620648aa8265182a309cb16409397aa2edc5e495772b8e2f7203cc0632d0a2dac178805517aa1eac6018b09002a0dcc104824916ae06bc0e18299052e0c041f696ef2aee2782025c0630012230402587ab009e003c4c28bc31611012e0318009176e2f3c117804b0ede1e8c007865f0caa2f545d587ff0b1e01e445c830f016a43aa03ccbcf00122edc031804b0f46003c32f8bd50ffe19545d5865d0b3608bc460915728c616c45e086e51f9a22ec25f80790b9207f46bc84e5099e2bdc867883d0d0202ac7da82652b3a051ca908c0880f3018c1cd88c1001208bc02587a3001e455c5e786551756163c32f8bd50cba17146c295dd161257ac30a8b5701561a048bc404b8012018c117804b1182018c1cd8009001e02a4a7687010b6e07e4ad286d32bce1da4aff84dd17f63d246c6863080970024031822f179e23041cd8bb70cbe518c32e8655130a455c5ea88eb002a24b42e795eb05de2f04ab782490dca06bc72140098096002403c8bd50126038c0318b8b265a1b4c08880250df6017439a85c304a504460888b571756018c460839b17aa44c450690b5023e2b8c0d78ab91806291c06f8a772a7d047e584806317864d8a088c8c100c602a418789851a7a2c245e1802481c7024c03c8bd50012012c09e80e301d20784187811f179255dc0af811117821be44628d1317ce07e479c835d06ca4dd48f48399258d0786071865516fe04f407481c900f22f4c0498bd50012012c5ab8201093e1cf43f581e115c633b446885b9275908066008b9125362c2430888d103172b2c0bacccb1419057e049813d01c603a40e488290e7a127c32a8b7f17a601e45ea8009009630045c8929b16121844468818b1595038e09e807917a6024c5ea80090096))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a044c991c70e3a0c0418384a3270d01de03183a507362c24b1f8b3e80db014c386804900ea2e4402681090fd6189c03188bd16ea1e8c59792630e0216dc662914f1612005459f836716d6594c5ea808506022ff42368ae3035e2794b04824280a701243138bb700a600940d1845e80a7018c3d480490c4e31cc1088eaa809b1954024c0631756014c0368bcf011e012445e8b750f462cbc93188e916120bec59f83a116d624b40b6858f01390126047806d004a2f3c5d58063178201345c88049176e1ea405086fb0e6a127c3bd8eb5144e29cc0048198809301345e0808f00da00945e78063041a1b943b880a925de01245c884cf179e2eac2c785fb16d62e74336901700ee4b0c768816502da29544238845043902a60368bcf009a2e440548bd4809b2f04024806d179e2eac031808f05f6163c3d48bb70dca01345ea87ff0ede22fc01287b900a608345ce94352cd2036c2328dbb1d7a2b744238845095a128c5378aaf1422385405d844124ba5914aee40bb84f6121416e89cd145a258428980e70d0e1912047c06d179e014c5d58063041a2dfc05d8b9d011e228c1d280df1782033445f8679176e1dc40998ca5299a156c5b5413380da2f3c06f8bc100a6018c04780cd117e19e45db87710176064a066c0cd01bf018c04783a500a6498a047cbab00c6014c05d8b7f1612182c047901701be2cbc52740df9612023c066cbab00da04cc5e740bb801e1e8ca76408f917e023c45f805300c630c4477408f80da2f3c02980630f521e8c5db800f154e2e745388ae325be59a41d08ca517a901b60298bab00c6015496787ab00da2dfca7688a30d4a01b402980630f5601540ab8c31259e2dac5ea8dbf279e2b8c523805300c61eac0368c31175614bc9cf80de80db018c02992cf16d601545ea87ab017655dc0368b7515722f045c884cf00922e445d58b9d202e1d6a036c04900c62c245e18b3f060201545ea8053259e2dac1f6837f175605b405d8bc92aee21ac1068b9d011e01b410f8e7b13c201845738ae90832106c4a584531bd2172416f80cd093e27344e78961183616043fd853a8177018c02992cf16d601545ea87ab10d62eac1068049173a50d405d8b0900da05b402c837f17860fb46df8e7b167e2b74574967108322e7c180894b1722278422988bf198637a416f8317139a27440db921120f6011a05dc04900aa50d45ce806300a64b3c5b58bd50f562eac55c8b91202e06e43ad408f80aa50d40318053259e2dac5ea805700da0e94aee8baf11822cfa036c055286a018c02992cf16d62f545848bc3175e2cfa029cbab00c6014c2d8862b1af22c240478b6b00da2f0c59f8049173d01b65d580530c562c240478b6b02da18740318bcf0b1e01b41cd818d167d01b603688bd00c60094924805317562f3c2c7862b1612023c5b5816d0f46005430e95a5189e24b459f809d8cbe299a047c08f059a01b445e806307421e8c9538bd500a60ccc5e7862b002a2c242d88d790c3a2eac05d8bb70ca202743ff8e1503a607e45588b3f13ca0214180836d068502ee047806d00a60ccc012870100c62f3c45e83a10f464a9c2d88d790c3a02ec6ae8737097208a482740bb8fd601741a8408f80da014c199806307421e8c5e7862b002a2c242d88d791b46091c59f81d3010a0c041b6834313d229d40e1406d80a618ac00a806300da0e84047892305ea32cc25882c72765023e029862b011e01b4029802525de2f545e08bcf0ef62eac2c785b11af2133c2f8806301762edc3d480a10df61cd424f84f92a8205d451140bb80da014c01292ef17aa2f3c2d88d7901531ffc024835080ef2eac5ce901725863a0c134406d9756014c3158b0916d605b45e085b11af217c43bb80a880a701b402986250329014e0368b7f0be22eac0318b090c6222fc029888700ee015448c8bb7299a2e744518bcf004a194466a8f170b1e1ee45e08a431492293452386410dca36dc77c84c9099a28445138cb516ae2a0c3f588011006140c81689132dee0f6403281b7065e03ac05d864712ce0ad2029c01500c601b45bf8bd502ae014c5ea8bab00c62edc0a38d1b179d051e1d0892305ea1eac6598249033a073a036cb6b028e18940368a7115c6053c5ea81571b7d053e5c88b7f175601545e7858f27e202a60248b9c80db2e445bf85f11756018c5238a53154e053c0298bd500aa01b401280a9103618f4a78414796d62dfc5d580630c62051c5388a6f154e332c0d59102828f2c245bf8bab00c6071c59f8b59001e228c0a386a4838f2c245bf8bab1b362f540a3c05525bd023e5e08b09167e17c45d585b10c3a35e40af8a6d140a27544bf808f028e2dac0b693c517aa01548228268811f2cfc584836d1756018c10681af011e2dac0b6876b1bd2084c195927108a6106420d802f13a6497416f408f80c6023c5e781c3809206665d592251739051e59f81990b62051c6bc4199967e2c241b6800f08b1051e2e58bc116120db403183a1060217c45d584cf0c62057c4ea8a2106620cb41ec819912460bd4258814708e506665d58bcf0b1e1dec28080b9031b0124533415f899e02141b68c071a924e3c79e91af195214547f140538be22eac48087a916fe014c0af8b3f060206345c88631032a2dac10783ed1b7e0da406f8ae313c21be452381af16c506565d581990666) (ReplayFast.packedGroup 6 0x2eac0078bd3228a2b2cb6c404d80122edc0078bd300a60134678804700c6062c466406396fe003c432404d80122edc480800f17a62f3c08c935b00931954b69404780a6003c5e980470fd601745db8049061e56c40078bd31cfe39d46788bce8093011c02487070e121f5cace926a8093011c024842b2029012e89f8b908093011c80a8049008e01745db87eb00a624040078bd3085a00dc291804b15821fa41e083cb0ca60284a31950d19e2359c28c404b8a4610b4023800f12020eaca0e81190ca603a4053959c8093011c136804918c2013401b94710095013621696b280931f4c29196272015011e02383150e124a7c98c82b7085a5792023c04916fe014c480800f17a601dc5d581190c1200245db8cf11cc22b2c02388b905fe0cf48a687112a4e4402023c049120201dc0078bd300a62dfc5d5811900122edc6788e611596332c48383d906a651c402687e10fca1b8c383826b2b3a00dc7238cd92202011a026c523009a337a029c9011faa550ca1a8063011e014c03a8c2700da4c6403bc08301d1014e4808fd52a86018c047943500ee014c7ce93131ec210ac01b804b9d2a012a029d3131202003c5e994352a8601745db8fd500c6023c7ce8bcf0f0a1fac03b8053114e0274054830f2bbe2b2c53f94cd0e3902a607480a7aa16222c215803710ba012a050c05d107609941ea409d984e56741ea828f1075023e32d943481070fdcb7740778d3610b497440758e0e1494abe80e880c7014c5bf8901286a550c454800f17a62eac08c860900122edc678806280db14740269477004e0adc1a98fc12ddd018ea668eac80a72404a1a95431faa003c024805328b60462029c9010caa50d2024c0490e121974a3194772ddd013638387092b3a22e43ef851d28ee0f52024c049056e085428e852328ee0d4c01b4049984e149410a4047801e577c0238ac8804b231c5c8400f80a6012403a8921004a1bec492804d00c61ea4522806d02ae2f540078b090c5a4784931831308be41f2007c04900ea24945b5805300da2f541f6804d00c61ea44908a451d4657245c88b7f00ca0dfc16b8b572dee47049d68507173a1fac24f8d5d001d01d6029804d00c61ea40418b7f0092023c1f78b8b0be218845848b3f172201d44198bc1001e133c5ce80651e7a30bc91d407580a6018c5c58b3f00921ea41f78b09009a023c3108b91010a01b45ea8b7f06ce0e845b5830107da3752036c0630f52012448b80552d5a0092029c04d16fe012403194cd00a61e8c0368367074a30c41d0839b161218845b58b3f06022e4428383ed07b62f540b18b5680db018c02987a300da0134a668b7f009202745ea8075179e029c03b804f1612236c3108b3f06020db45b58b9107da141a04ec91711d501d6026806300a61e8c03a80838092018c4518b41220101d60268b7f17aa055c5db87ff00ea2c2430780150092018c029886b004a020c59f87870f465334553836d00ca2b8c2df8bff148629245b58c0718722494391808f035e18841228b9103a65b2203ac06300a61e8c02680491c0e2dac5c28bfc80a701b45db804d00922f0400787750dca228c03a8b910c4201dc5e7802500a623b40268b7f0092018c1d2839b16121d44b1a87ff17a9023e055806280ef01240318921016901d6026800f11462edc5e086e50eea53345bf804900c617d4267807500aa029c3d581571612005403b8ec31506290c0d78c6f1ef2091203acbc1009a2dfc2fa800f114601b45db8049179e0094029807517aa58ec93e8b57161240b4032845480db0134a668bb716fe012403188bf117a2e448808bc1001e1dd43728b9d00da1eac5e7802500ea2f54b1d8b572dee40b4a39870b10da473203ac7ff27e901b65db88bd17821dd4026800f117e57248808b9111822cfc1088b7f0092018c03680a71e06099a036c6e50eea133c5848015010a3cf422392d114a1014e5db8bc10eea01340078049122e064a026c04900c601340368bcf004a014c084809d122e2f5403a88b5117e22f446b8b910cda2f043bd80a1176e1ffc04740a18e6a1cdc25d81c9287101d6024809d124a2dac48b8bd5009a01b40128109179e189c05088ef00ea2ffc17c8bb680eb018c0248627014223bc1cd8b3f013a24945b5891717aa01b4012805315c627649e281af21e6012404e891717aa018c31380a111de0e94584836707362cfc1808ae313b23e3c4928b6b07da46a49e28ae51d6e2794540804d00da00940848bcf041a2edc03a86510ffe06fc3ea8b910cda489c4d6808508d22e4c9c740a18092027448b8bd5009a01b40128109179e018c3b787a90f462edc03a8bc10ffe2e44336808e813b0134024806d004a04243138063013a23b447487a90f462edc03a8bc10dca2e4433684cf00ed0276026804900da00940848053179e189c03188b5118222fc45e8211167e2e443368bc111e2133c3bd87a9176e1b94023830115ba1c2c50a883d142e1f8c79e8b090cd250ec5ea828d05120272036c0490c4e018c49087ab2ec9014e0268049021201b40268bcf00a61c34328804900ea2e44336805317821b9426787eb0092189c0318077011e23b44608b3f008e0c0456e8a15142e3cf4334943b26262c245ea8295013b2ffcaab8b6a811f1b94267804900c6083448b892517aa2dac6ac8bfd07da2a2c5718f531a2a)) (q (ReplayFast.packedGroup 6 0x4b0c5c880c516120e1c5ab8ddf15a629d45688c431d6e163c309956503f602c472d82790d7a1a1c0ae810d176e00646b18b45108e2582086c8c707261bec40d82131a7a43ac25c81651d0208fc15682371ced02de9778dad0ede084c5e540b1a5de2f4cad887911e2201cc9778dad17a62eac5ce8b57167e577c72d8ac9202e031458480b100b201f407885ad12bd02c65d5858f17a6184caef8ad314ea1af40b48ac9180e2b445138acb1a022e7472d8685178235143438b3f021a310405880b7067e0cc419785030a0210740d78281093e46d474084ad176d04365e98bab173a2cfcaef8bc11cb62b2c5648d450d0e301ca4a40c5a07201cc30f890d02a63cd4338865f121e0314132957d288e049ca14852103721794ada88b703410316ab2839f02a6197c039903925de19cc79a86710352243c177810d0b8e36140b281bb006e1aa4ab996492e1250a406285e6837702646c4843102b20c642f388c303d1059626c8f50821b0bbc1cf946102ca04340dd84b90922124c54d87e7263a0c6446187ad2b4209020ddd6fb024e302412f88b7006e3fcc2f441538df61c1c38481530375084e37d881b2e6a1cd425d84b90cbe049c1458f3484232edc5e492fb179d043e3388f350cbe30a40878562835319c479a865f04c606a2107c385041d082e10595a110ae1f8a107c78d037a32aa06fc70901bd04ce1c18132841355b42c98595054200da0f4c49703d1063637f86f90319080655d89c683fb1bf437f8835001a4c4c1e841e989b25a420f0c965135e07a2048c17b0122035a0e7c6f91dca1cda0e5ccad2a79071e62592248373484c35441ad85463dda0c6c6fd28f21f420a9c6712669053642e87e8806b00d401884c2829701ec1a3414980424f8c1488c66821323143b240e59a521cd2069cd6118b6500401b40d19cd2184c56640cb8e121f9a064c8c5261102b601a8393055a34e2049c65f001e034cabb80c90caa052c049800b020a00c449580d12a4e518c3298fc309364db4acc80cb116e230c05680e502920f547cc82890211052606980d10296032432a81050062549c7e180930ca6126c9b680cb11860394056959928c624acabb82930536042644e8bdb1c762f4c73a8bd4819700c4a9395771976179404c85f117a6367c5658ccb0195034e04986db0a4a1c1ca3182652afa0a6c90940d18126002c082803101a20c3c21a859881a319540a580c917aa3fa45e995992aee54e4ac08b6a8193024c005814b0caa0414018842d01a6166445c88b7029a0c3ca318fc30cbe19741fb9083051e0a24064817902920d8c2f785f102a611cc08480d12c8e2f4a084c92311c208bc08441538be20d9c23780d10742239caf88109869e10da068d577038d0326216814b020a053432e90831eda518c14480d30cbe55dc01986531e0e0fdc049800b0062166418782ff0caa056cb8b847100f60d9c06483630be2239400a8929075a0b8412181d301a22f440848b3c81a3063457189e519da0d0c4688b3a8193034406485c8829b1a8c049800b01a6054c0a6842d020a00c42cc88b705fe22e40a586550762197ca3186610cba55dc1fb9083051e0a24b8b847106ce06e40d693a30742362462e81c797aa06345718ced0eb906e6abb88e50be20d9c2208635073e1fd44688acb199634040c68bc71f4e2ed46f796a10fee0fd20d6c14d08e20d9cabb86a3006206b40dc8929038e130417085c92a721fd402b88d11596332c680818d1af9071e1b38769092254e42e49381073e1fd40e1c8d11ffe2b2c53f81c283735544491853c835b00cc05681ad124610da0d6c92901ca165c44f40d3885a041432e946304ca420a065c18d17a9024e082865f28c6309c8f4842d0196099405d8293052e4c4c32a865d0066003c49581b9116a1f8c04981ad0ebe0394af880d282ab2f4c5db95111781024e065810528c6099461391e9085a02ec98981b9116a10d4007865502aa00c460485c5012658e490540939192024c12841b9820a06e432f8655184e518c8f4842d001e24ac065826501760a4c989865311761c043ed80e5113a09420dccc270371070e5e48bb7164a107c5ea40cb984e00cc06581b982b23fba0a5c105001e052cb7884b90dfa002c007814b020a518c7fe8d83088a1cec14d8c4482970564a3181c3039606e4072815928c6070c0e581b91b06172421a842d02aa052c32a81c7177218d20e5c10528c605546c796050972041c6138e231811071e2a2829f09ba309a0e1c435085a0564a3185c50b8e06e407281c31b06005c1d4970a83870414a3185c70372171433093b527020d8c17b87572e2106e60198ffd1f021bf406541ab84da0a0a0d1c7fd0ff625520ccd6fb0bd106565648d4915a2310c19c85d883270fac691418d9fd2240a00ccbc1176e1b9400c416582f2026406c4163adf603620abc59f0c1239220a7c7911c2d051e1c996e48267183c03290f68213491446840e7918e0e643a340df984609b420540db8dfe1bf40dd40cf8c0218345b640cd8ede1cd45ed40bb806200cc05280ce80ab01545e940b58e72124463240ab87f63efa054c779107e3a9a053c07b0b6502862a08c28813b1e2c469408f8f4e3472041cff121d501de032860f1af501b625481ca80c7204c0494053851a3cca026ccf10f0a2f3a023c04d0caa00245db804716ae) (ReplayFast.packedGroup 6 0x55bc613809307aa09940748bab28c622a417b800916fe2edc304804d01bf12bc756409381262f5402380fb025e037a07dcbd52ade024c023810d05ee0f6461388ab06224c4c004832b04ca47a45db80570fca10440268c090a46233c03d9521159200dc60380fb057504365ea82f7008e5992049c00f2ade309c455883d05c2148c3ed87dd0fa60f5c1ea95730822537476b941d07b200dc04984352b3204bc1888457021a302402b832b85ee00245db804d22a1043600795992ade5aa40e9832b00120554461810c8657003cacc88ab167e0bdc5bf8b9116d62f8c2fb8ac91972301c60e42e18ca655bc61382e101d2518ca0e83d117aa011c7e242e1a3d20b249b2429daa1615ec38382652afa0a6c1e9921318a909f64538acb15a229fc621871d093e2512083c10501fe14943838107266259240138517006d069e13584332049054e007820d0dc60bdc5848bab04a22dac435816d1b9a2b445698ad5188629d44a584511f8e064c13e81531bd617ba0a9c2f7098a137c5e0877f05620b7c4e78c1b0b125972068cbd5161203445e7931102a62cfc187912b1cca026c463936d0aee12640d38d851812197c08086a8834f0c3c0d394bd06c9054e5ea80d1179e4c446d68b6b16120bdc1ba832b176e0c041998acb1a022a5416c815300ae01c4107833125b20cbc67c8b25035e0f641f5865f173a3cd4170829d1792244412586e7146e16b483d8db112b21fdc3e7415397aa03445e7931116120cac5db83331b52054a199cbab2db20bda0a9cad314ea2b246038acb1a022f545848f3504ee197c5ce9461093e03445e7830106562edc6d68b6b05ee0dd49888bab0b9616c4199847d092a3d7c5e489110f16184c5bd86e70fee4bc482085ad20f624d44ac815321110cce5ea8b0928c219c40688bcf097e0cae17b8dad16d60dd419b861f06020ccc11ec00f1b5a4c4430f94610ce219cc25c8c27021e5beca808c090202223406c80d7177208f47d540d1801e2c2430f8bd505ee21ac1958b3f060256c40688bb70cd22eac12880c517920ccca30865f09722e743c893b11cb6309c5658ad10d0a1a1c14f810f2122310c5e08e4d00723104aaf433380ae01c466b85c701b63ecc39a432b801e026c463948d0cd20942068c00f05ee1e144358b0917aa172c18086690cbe2eac1288b9d018a233c5e48acb15921fb43739091180e38740db80d1122228da068c5ad126a054c068431986123f2470c4317833e4b52101d633040652da189caf3121e3cd413283d2862304bc20742358e1208d2186c30f1f9a4554ad3430b861e3a2217dc26b04090be697b836908a643e41f4896285ef003c5e940f18dce2b4c53a8acb152a2a944ac8ba10fee142442787c681d7234456a894b15a629d456589f110d606fc0db81bd164a0be417b967116ae008c5b58b3f07b656ec5e490bb01e242445ad8ba101d50be656482f918f2272a17ccad512962b2c680859f20f616ac2d689d1127625d45ab8b6b07b64e44197816d02d601a217bc70d009d0b861fe826505390b661c0921a853b0bc414e42d78e124e5a147c3ff060e0a3a0d0c8c5061e4db474487050e061b2cad3949106c900fe01f81a0844f1e4c11342cd915a1c54ab04005800a16ba161c6fd17790ade461870103f22de4156935f25ae43ac05194ad296d004e3b986e5159629fc63681bd15a2289c6808c99095e0adc00983870d12377c4a742b78ee61b945658a7f18da06dc0df8dd115a2289c64c84af0c26140c29b958e844b12bc30986e50ee64ec46b48acb037e089215ac27f05b90aa63f0940b113d0a9e3fd8e74821f19cc08742a18c1a0e044678acb1a0242dc03388b11c910a560a08145217903d620983db06022b2c5648d0113e2301c85b8e051e3a0cbc94583bb00be04ec07a8a37131a168449c4293934a0702147c5a9146d08661ca830f0431023e17a808e832b06544694289801a0f42143c13702e50a0e7ad96d684f71c7c13ac327120909a631484c684cf43b45a3426385ea412a129c41b17ed09269c4830b067d09165648d4915a23adc88885571e5e3a9a11fc0890682051489a42378c2244ca11ac315096902466c28090845f44444218bf6845353fc058421f8dca345415881e0843b128c38e411d87d6047210ac1e708320cfa109cad512962b24603841b026e113a0fdd09d19e907c60b8845283970c048d8401d803a2e8485488010b1a0afc35a86bd054e1a1c0b68f4483770e7c7de41b985ea555a0d5c471112211d20d4c0651601068601d8340830f00dc2c9869d19d505a60de902a82a725e4342868717ee02348d841158be645d481893f0807b00f408a80f2829b07c40d541278dfa124c39a410d8e0258cc292814d030e0f3205bc58b198102c64b081a280e7049c086807325de36b45e78b090cbe2e7405880b70fd6206c00c40b7a5de2f4c5e0950315a629d45688c43144e3adc1c38dad179e01cc5d5858f016e3cd43388e5b04f21af413b82650d0e05a40a987b5164a084c8578bb7003212b45a28c1b0769054e13b8bd31782540c5688c431596340453f8bcf039606bc0e49523176e006437292b710025d1a093c0b700e64bbc6d680c517a62eac5e08b91227e2b246a492c30849043603992ef1b5a339c062953881634bbc5e9807317564ec45658d011b5a2f045ce8ac91a92))) (q (q (ReplayFast.packedGroup 6 0x2c9225ad4dd07a112c637c8be70f3a568c39a44ad92660f3a253d23b078503969a480e489371c0c26e849c89331b5c44e40d38df21e640694497918e5bf224ac3c1078a009a249c1f925ad023e493808e89170f041e28db5124e3ee445294dd112d11b6170847488571bcc21544618f4e249c17a817d1a3a5c5a215c6f518250b1e376975a84e71bb4267827281f3249c0dc87a705ea03e400a8e5d058e090a04fc7a705ea027c39a43d79cca59e489541d1984e00dc2b381d107ad03ae34083cb08ca1ad462d857f01d50d3e0058a610796034a0cdc8c503f214f207dc2f501f6066a0fbc79d0df2216c0fb82eb0ece227c1b8873485c71e9c244812701fe0ffc37e87350a960e5a093c7a706d20f941e681270a525c8c013856905e24f8a144c30f118e4db49e1846d2aba119480c932f06d1067e48983cd18510406144810101a503de85687991c46067c2b3802701ee0f4a144c8c3069e0a24080c03102020c5c1e9428998b603ac87141cf984e1e6437c839709120a2201acee30f32121401a9477215a073c216842b18b65bb4171949b1e76118444d41cf8f32121461390ad1f1a12146138200806b51dc85687990df210a44628035039e0c5c1e98101001a316c261802727ba15ac0a444898dfe3c62242c6fd09721cd2240c6f90f3a4dea23fc3e508d111be37c95f687af0ffc1eb43cf8fe61fc44aa426188520fbc55a947724a6009c1e7828b04c20b0c1ff446d87fe1bf445d4469879a009a232c3cb077a00da231c913079a32b222fc7052c7111663c88797163d115e47c937888ab184c910444b8dda4a24a7d44498dda212464644478b4a1eba222c7070939110e1cf847b0256036221ec30329a510ee3c592a283c31d3415881e100023c02049c8ad01250456341811482bf180c0af40b38c0602ca21bc30520810de62678378874f10a41d342a18f220a821d0c0210741109e34e8d96883b008499844138c7219ea207c6390cf9102e31c8676800f18e4003410b8c72042a204c6390a55101e31c8526880b58dc5ce43ffab3a2e7207ec0fd17390ff628f8b9c87df19745ce43e58cca2e721f1c64f17390f863268b9c81ff03fc5ce4105820a2e721e6c66317390f2e3518b9c87931a6c5ce43c78d2e2e721e2c65b17390f0e32c8b9c8783195c5ce43bf8a462e721dec6a117390eee2928b9c876f14745ce43b5920200247c943b39202002448343af9202002473f43ad920200246df400b8e06230c00584dd069d024e457809287571be45cd436da7a246fa11bc36d046d073e00581ce875345ac42a43798c020de21d3c395200d0a9e47982a683fb22e40fe4111924e04421d2c8f511090e8e1ca887a874304bc8a9439d801214621cdc3731c05037e30680de872f1e9c7d540d3918a034a08fc797023d02ee40b80ba8723247c801429dab0e0a721c5d37705ed0e26217940484330ab410c41658e0e0592052c30f01490e0e462940086ff1e74abc435b8e0216da18ac39906b5043e18a810e809b013417b437d91862b1a195d22906550deead882f686ef599417b43739ffe0bda1b8c4912a590d7e62d835e86b7026c46381f929160d6c45c90eb09ba52dca0e85ee86d3194c5ce42c181362d1c6b290ed03ea3b3c15d82c1059222e487584970fd10d8e3bf965e86bf1e840fc88c51cce15546898499117234321aec29d07022da21acc57925fe21a4164836485db17bc2b584e28577231c04d839906c103ae44f889b05da0aea024d6fb0091003e00780ea82ab003c0aa4355801e45ba128c00f04a1046600781188033003c00c40cd801e0332011c00f00450d4e0078bb28477003c11d4351801e577a1a6c00f1fbd048600781208693003c1de4347801e54e21a0c00f19cd0cf6007862e8673003c1d7432b801e2e9a188c00f07510b8600783ac8577003c495429d801e2f4214cc00f0c6909f60078632846b003c31b41e9801e23220cac00f0f69056600787b6829b003c3d9410d801e2f6a083c49f28cd03ee121839f0029032e26980cb280503a630f80712021037e3c580de81970ac442640938dd21bac98340758c02133c0ca405d8b3e3ab2004c0092aed01260358c08808f2aac4264009a86a55bc00481050092309cace826d0e12011c3f48f4705ae307c29194dd297a10f2023d56f00120124ace826d0c9e032c007805d2ade00240829471107a0124ace8c2717aa4c4c41d8f6105320bdc0239269046a05345b581d303fe2c941c581548093003cab78009020a03fc4538107176e0bdc5ea804d009223345658a7f01d220f4a388bcf023201d43ff80930e3a2f0424f885f17f503a6383950b2afd024e3f585250e0e229c568827d1886009c3a4854d22d90126007956f00120414049950b28e20bdc02481188127003c29287072ade002408280ff004e03a4a31854b0a9e54945eb849d28e213740f44009aade024c65b82f701f6518ca86800881f732dc292829c80132f5417b8009176e0134ab780fb061e56c44698acb114e03a4a318bab16fe011c577930116d503ee00780fb01260bdc2928009176e013465b86810e0e55bc45488a707ae0f448f48fef04d62a8498980e92a1a549c24e87e102322e44262883d10a63b445e040fb81260bdc2928009176e013465b87072ade22a4a0e81590fd22b5c135950d16fe00dc6f38eac8127) (ReplayFast.packedGroup 6 0x194400780cf299a0d32007c2f716d601840078409104a21ac05d86692cca16c42128bab16ae5594b7b8bc10efe0f6c47e820d0f4e12241b19151090a00e45658ad115aa34044f88d451886252c6ec80ef035e5cd45e48abd089611244b2802f12e624e44e98041036a479a030c425081221ac05d86692cca003c4808113032606845688ac915a6310c603898714ea2f0406886130efe05b40b0806117921bec9b68b3f0602085403e80c3083602046f240c392ca00bc92c81f280fb016403e80bc80c319a4b3280bb084a044c0c9890101a2342c05d8bc10dda19a4007966508121094089819303422b4c53a8613120203440b68161015e1dfc56a894b130e2b246038ad118862b2c1d886810d0e018459f830f118e4db437e94b32032131427182b10e9a27fc0e9815306720d82030c6870dda23e40b681611a020c0410a8d45157a25842d68c412cba1d342c484f3018601844aa83e91bd238a20d0c82511a2233c1a0876f090a043c1eb8d850479064e5ef88d1159235245e092c3172105ae182968e822719a45d540bb8cd2003c204882501762d5c15a80288177003c3cc8825090a4574771846f1852309c79a810f09020a44145829f040202ec79d8a331a1d03be47e80ef2ebd03c6181907b055501060b580408107020c9234047808e106c0a185b2808f25ac349400f8cd2011c17b8b6b06ee5bdc5ab8bb704a22eac1998613159634046ec842511fa003a041d157010622ea023c1130cd2240421282f716d60ddc0688bb704a22eac30b8dcd02da1e2c4358ad115a6310c53a816101e22f2440a819326da0c2c463830d0dc62f0468586810d0e17bc26287490562011a0c9cbc905ee2eac30b8b6b02da37345698a7502c22b246038acb1a0209444358bb7167e0c0416c819317821b9410a8ac30d6e185c6e68acb14fe02bc3438bf71472306c4078061043a09220c9c85311861c0401192cd05ae080a078c2f70cd22eac089890101a2185c2128b6b02da37345698a7502c22b2c53f8bb70f160ddc3fc80f11a160cdc17b86171b9a2b544a5816d176e0ec43408687023a2f04561819313fe212c1578154832711440c98955171a25841518154823b4db438281a081e30bdc5d586171b9a2dac0b68ad314ea1adc47c82f7176e1b9c5d586171b9a2b2459f8301139616b4565909114fe1e2c3fc8b6b02da2b4c53a816104a221ac31d965d0b12117c39f80f104a6306c030811c81e323e43738ac90602272c5658a7f0ff22b544a58c0708a2064c07892f888bf2eac5b582f70c2e37345698a752cba16243438b3f06022b2c53f8bb70f161fe40b681611592301c5688c43015e2f0412482151882018497c91b52349087690c821c886b230cada85e909ba117cb7d41a1918e4db40d08703086610d4ad394a2822719a41a384090226109417b8b6b06ee5bdc5ab8bb717562e446b583db11fa2b2c00793c68227102433484251e6a044c17b8b6b17562e446b58ac91a924b0caa38bc082273cd413b84250cd20d1c17b8b6b06ee2f245db8bab172235ac37388f903ae1e2c2d28bf115962b4c1828307146a29d4698863f0d6e044c6d845158a2a0414a38451d91fa2d5a286c22d01a905862c186850d7501a6226844f02c201a224dc8d5159235245c884cb0d1a3e2220ccb6b167e2c245ab843917211026334825087d7126c20480330ae63b7a124c34111a22b4c4c38a750d0e1a145b58bb716122cfc5e0816d2cba02f4061807d09e6310479241d78d062e42078c2a31592301c5658a7f01e241ec12481d70fee255a1e7c2f716122edc5e495c70f160e1c6488fe087032a046768a130e3e0c7446741ebab8e2ff45ea416785ee2c9455d8edb23b902de17b838110d61ee4420836b0fb23a9c8ee8bb70fd60904592405b979e0bdc8a48ac91a9218042e5836b17920ec42d280b7028a016c420850d0d1a132c2c289c4828b05149b340b78df21064afb8b3e80b723e42d282f722922b246a48c0715a23adc5658d010c0235043c8838112ca2fdc4b089ff135e0c045989091126a021c1a185d70bb207ac83780b707d6016c8a840b7879e02dc8da406982ce4bda01fc03f00d1146e3438bf684a710641294519960206a41c392d28a2f230ca1185e48a2b03fc2808ff707fd142617a8da08a0f151caf8450187761c1c3f044459a2e3d9426284c9126600e41dd8bef088913fe40581bf0e3d058e3d3816289831c1476341118f420bd4671941b0222316c76b869f098108262b7820889f713b45c083e289db22e438383ff07a90f8e132957d29ba0f8c841416f933205ba261ca630b81090637c8ea083e73d94b968f650e961d240f395f8838b07140f982408333188c87684c3118606621fbc18509d2537424a83f72e1113a61df841d09291396082815a876f4b3438082d70fc20efc1dd83b729ba00dca3b8f8a89c3309c8634163890a12246c2816289af1c0442e84d688071f8416283b7004d0ca68768e24856b120479a429b8b1e0ad415941bb85ea33e448e81ba84eb29fc66582750e4509ee53f8c990652432a0e6ca7f199609ea0d5c83502fe0fe40d5412382f2362404c829b0246056a0a5c8c309be32040e681d3029617ba0a7d3b1191e053a0ddc4030375135e1df87e0899b1be46b044c787ee50ea261c62318b11306461921c80ff1a0c03f44bf870a)) (q (ReplayFast.packedGroup 6 0x2f241bb96f702da2f0455e8acb19fd05b6017816d1792003c5bf8b6b005e2edc37381a1262237cc5ab83772dee0f6c0b88d010b6a28da0d0c00f16fe2f245db81a1178205dc6f98b570ee61b9c1bb96f72e922b2c53f8d01146e2e8c6fe87f9217238020d0cbb7001e2dfc5b580bb005e013c1b9901b164a18344698acb1a0205dc0d9419b837a23e42cf86e711a62eb45658305060e29fc64c87f90e4203bc7d141938ff22552077c59f2e6502ee17b802f001e02ec1bd80ef0786014c5bf8b3f17822edc2cf83010dca4c445ab88fd146e05c6565819a80a7205448d93110df631f40298f2d02e23cca077c02f0176205442987010fc6014e48d80532d0d02ee05d85cb001e05dcb388df303260f0c5b58b7f167e2f245ab8bc106ea167c18482c70dda2af44e588b3172e0c6456589d513ea07940cd870d07b637640778dbd087a0ee48c3824d052625e20cdc00f16fe05845db419382ee37cc017891b001e0f0c5b58b7f167e2f245ab859f03262edc412816683270c241ba86e7146e2b2c0b0c60d013902ee017891b02c2205405d93110df631f47968f3307860a340b8c29717021f9c5ec8406817705841bd86ad001e05c45658ac915aa32646808c07129605dcb388f1116d62dfc5db910117222cfc93c8de5009a17dc9be80ba82ef4c440174171819e23420b0c02f06f60584988800f16fe2e4459f8bc917821bb40a94161805e05840b6c8251236059e3cc86f92d4e350a0b0c02f001e2dac5bf8bb717222cfc5e486e706ea4c440a9cdf32be62d5a0a5c3c7168d04ee6e38b08822f0c3c839843304cd044e5ab90e92e69030e1e385e481772d5c17b85f716d659c459f92310872306c4cb96df1bb502de29c8e2a80d31ba460940618dce3012017c02f05ed010e53f8c99146e56a4636402f801e2dfc5e787910c1a00bc02140478c4610d2017c02f008e1bec40d800f16fe2f3ca268ad1128e3adc24f8e810e6a01a40d786fb093e1cd45b5879d00c101a60ca97151e65018680d8b2505b6089c27b8166808f003ca668b7f008e2f3a02ec59f15f1016e2cf83c2808f18343c8804380ba0f0a017cbc9005e003c0218bcf05ee2dac5ab8b7f289a18343c88ad115aa3adc621894b00c202dc4389159008e016c5e086ed089232542628069082e10545fb82a1183501a65b582f71aca2c241c683db00d1016e007802f00862f3c03080b7008e0cdc17b8b7f289a2b4475b879122b22dac4388ad51296251c5658c990c1a2d5c39f805b20362c9416d91dd0b0a02ec20b841512ca2fdc4d783dd183607b422981172469011e17b8b7f289a2b4475b879122b22dac4388ad512962b246038c43159634045ab8df32ce22cfc1ba83091e3a030c5928047178211247b29459211651b44aa83df0425030e1ba8f1d06120b6c8ee8ac503b611442c283dd026e2fda023c30905ee421c02340b780c20bdc356802f00862f3c0078b7f289a2b544a58ac9180e2b444a3879116ae2dac41e8e4d2e9a210442180b7066e016c80d8b2505b602ec20b80c2816f230c17b8b5716d659c459f83751e3a074c2aa90551649018617b802f00862f3c0078b7f289a2b544a58ac91a92301c56889471d6e2b2c68087910c1a2d5c5b58df322020dac5c8873f00c221c48ac8113066e04ec80d8b2505b647742c280b7052a10544b289af03da13dc756413b8df20bdc5f3879d210e02d2089cc9905ee2d5c5b59671167e0dd41848b31047e48c4b1e930680c31cfc5c8800f22020bdc5bf944d15aa252c5648d49180e2b444a38acb0f2218345ab8b6b1be61ab441e91111086018419b80c920362c9416d80bb052a030e4ad8965133626bc0f6801105420f6c0f840bb85ee02dea268ad512964152030cb9119320bdc5ab8b6b2ce2106459f80af06ea0c2459892311e3a08fc70c963d165a37b202dc6f90f3a03249ba82c90335011e37c88c30f3a052c05a91148087003c17b804102ee2dfa020cacb14fe07ba017c2f717922f3c017800f00822dac1bb8b7f05421e44a268acb15a23adc62183c30b3e15640218b3f061e011c4388959053e2f047368abd099205aa023c46f1c99010e3c885590b3e23e4a268ac9180e2b4475b8acb152a28d46808c990c1a0a842e586ad06022cc49868abd21222f04461804310e2304c2534043860223e441e884110861f0c3e287bb008e1924021938f23a6074c4aa855520de2c92021c04302761f2a020c00f008100be17b802f0d5a003c0678b6b06ee2f248808b7f179e0dac5c888d105421e445688ad51d6e289c4a580b700c2016c2ac80bb167e030c347913513be04d4262845117ce5d5a061c8d115aa252c97b8451089a0fa408940bb91f2234456a894b159235246038acb1a020c042358b31212249e49834061819e2f245e7879111a22b4475b8a27016e0dac5c88b7f22021ab403080bb1156234456a894b159235246038ad1144e3adc5658c990f220a8411f80c322b221c417c81139836265c6e381708187210c3de895b12ca4d744cd89531c6205c417c84ab24663bd4ab140b79722132c2c284f9093e02da030c0cf17220dac5e78b7f22022f243568061017711bc59f406191a22b246a48c0715a23adc565879105420c0411f8b312c7a01848ac8871260d0186421822f26ba24d40439134805f00bc17b4041acca00e6a668210805f) (ReplayFast.packedGroup 6 0x2ec063819f007a205400788d1159632645bf859f0b76127c07a86fb0e6a3a043d38abb2aca45945c080a1014903d6b3288d1159632646eb8b7e81a72b2c64c8f5681770bdc1bd803d01a61bec063819f005e003c5b58b7f17562cfc759859f219a2b2c64c8d010b76127c740916b035e1e9c71480bb07b203d2069c0c7001e0bdc5bf8bb70b3e037a063c03d033e00bc00780d3018e0474ab2811d0f4e556a07ac88118f9031e17b8b6b001e067c01e881501a6031c0178b5700521e9cb9a80f516fe2eac59f8113189206ca07ac06303ee4b9a069c0d305ed031e1e6803d033e205428a8c291b82031c07a8ce904d613b4ab940f5985203d41e940c7902a1454614847f06d209941dd80c681a72dac0cf803d01a604743dc886b005e003c4808b7f17562edc7598b57009a049c7308bc115962b4453f8c991a02289cb3296f705b242dc1ed832f00be5b1c789894f2041049eb868028823b205428a83cd061e30a41ea80f584ca0f9401340d3805e003c759803d005e003c5b58b7f17562edc59f837529522b2c0698bc10dca04745ab830901ea0f6c454836c823b52a45658d01193229fc1ba804d0f7224041d8830102ee51a408e88ff1732257208ec375060252a45658a7f1a0232640bb86e515a2289c4a792f081a700f40cf802f0046559401e819f102a214c38083e5080500f617b802f001e3acc069819f023a2094007803d16fe2f240c9859f16ae2b2c5648c990b76127c6a1971b178100f60c981391782034c0078b7f005e2eac2cf8bc916d6049c18783b1033e04744128acb15a22b4c56a8c991a022af46218a75129616f42dd82a500ae127c1ab8305007a599434281d7091e2c2419b817702ba10444ff90730696112a0aec44f089a05740da403d946a23e42cf863f007a143c0b5898c836b075c34281b5164a0b5416790da836b026c3d382bb0732143439e413981a6003c5bf859f033e04e408e403d8b3e326401e4127805e003c7598bc903262b2c64c80d3001e2dfc59f859f024e2f041808abc824f167c0cf81270239064eb3288d081a7003c0178eb301a62f2209cc8251a86127cb328cae81a7034c3768193033e0474b3288d1159632645e088ad024f20946a1849f0b75034e0c9811d033e00bc09c8b6b036a034c0a98b572cca5bdcab2812711a20f6c3d38465159648f417581f51a022c246ec83991eb906d60c98b91036a064c09c81f117822e440178bab16d60cdc0cf811d2cca23445648d492d7a23445648d4909aa2b2c6808c9902ee2b4462183b10d021a2c0f68b250f0253f44ff8bf703e622ac8378c1b095630020f9d241060a0c1c14790db13f20fa42fe8f0083e32e4408e846f036b37ccb7b96652481049e0cf811d104a1e9c09388b921d61cd425b83e5072d049e0cf811d104a049c3d380d3118e309445d86fd2966406417680fd080a0d6444f82f108d1054e05b890f0511034e463829f01a643ac1e580a319a104e60c9811d033e00bc5b58bab167e0dd4a548acb193234040da817702a604e46f980f516ad04e62e58bc1167e52a45648c0706ea0c0410a8ad118862b2c680813903e22c943c09593090e41bc729841b1092259486d897b1a16000404641f1816e2094171846507c2243caae83e5079a22e41cb413997822cfc34081ed164a1e04ac98e530286159409c415397822cfc5d594a91592301c1ba8d4915a2310c5c881532d7a2f0459f868103da2c940ef87812b2617448d241ed904a0b8a0dacb6b167e0dd40cf811d104a003c3cc86f91a86127c1f283cd18020e5c5c8800b1b2906cea5483631669064e0078b7e823b0bdc0cf802f001e2dac5bf8bab176e182408e838b2952384c59f804f178104765698a75159629fc0078b7f005e2eac3048bb717921b9c5b5819f023a4224b3281b317821dcc6fe87f912ba306c4e981f1032622a46f981b5164a07b458481f3167e0c3c15d81d31ba21ef40aa41f395aa252c5688c4310d6575416f8de108922fda0f6c60900ca10ea0c9ca7f03261fe464c86e7174607b20f8cb7f15923524b5e8b90836700bc0078b7f16d62eac3048ad314ea04748448acb176e067c0f881b316fe51f45db41f18c122b4c53a908915a2289c5658c9914fe253a0d9ca7f16fe2eac3048bb717921b9c8e18a3706020c1c59f804f06e606cc592411d801e2dfc5db947d176e04745e087731596340464c8a7f001e2dfc0178bab0c122f243738b6b2cca2e8c0bb87f9032607b68458a37060e3e8c2df83252a6906d63048acb193229fc0d0411d801e2dfc5db947d023906860de90e0823b1a045e48b6b033e00bc00781a1009e406c0da811d2ac906d60278b2506e62b2c6808c9914fe2dfc5d58609176e1b9c8808a3702ee470c18381b38ff206f47d1953483432b445138acb1a02326453f800f16fe00bc5d58609176e2f243738b6b167e0dd41808a3702ee253a01eca350b7a00f48c541939bfa064a0cfc02f04a105deb6a973282db0f941e68c290e8502ee40d87e30fc22aec29f8e80816f067c029c3e519ad00be17b800f16fe18340b6802f00a62edc0268377001e2dfc5b587b9017621ac48088d315963264680817716ae5bdc1ed90b9159e414c16c8b25009e0b045e08b91294202dc789417180ca514ca408a0e80a7014c1e1416d801e2dfc306800f16fe00bc1e1859f2622)))) (q (q (q (ReplayFast.packedGroup 6 0x6bc2818d270172115200ec00b1062513a00cc37b00162f3c020800f10361bec00e8b252aca2b6c11e8acb193200645bf8eb30b3e16ec24f8e8122ca2aec2a08b810816537497a4019979e01041bd801d164a2b6c5698a750016559411e8019175600bc007401d803202bc00586fb10362cfc1bd80411756003c220820316fe3acc4688ad314ea007440d823d0082080c5d58bcf2ab61e7423f83e51cd25c54340853f1b2a2fbc1b481a5275d00764688ad314ea2b246038ad118862b2c64c8301179e03bc2cf81570b76017c13c80bb093e09045e080cd0b1e12840e386bd011a078c8a5401980161bec40d8b3f00822eac0078b090c2e44e45658c991a0208445bf84250406559417083fb1e6a19c4132841d17025374203831305863d6c1488470801701045d58bcf176e1e1400c8b7f1cc22b2c53f81ef179e2edc3c28041175600645bf8e61159628d46808a7f1d660074005800f0882240401c8b25005212fcab281bd03da28fc72f938301c234c45c84039979e2edc3c28041175600645bf8e6115963264759800b1e2e07b4b7b87851cc22b445138acb193229fc007822500b62f0491b82b71721006600e800b179e2edc3c280411756003c220803917921b9c3f69215164a5b64309858f029e4d2c00c82bf108606dc0df831502ee0b745c88e09139900e600e800b0082003c01c81ed2aca01cc00781f11d1210c421794ad010500e65e78bb70f0a0104007801d018a2f7c4668ac91a922e440058bab29de4e64262807b007255941fd8429061e52340f98f671ec2231417d4039801e0184039401d96120e1c00e803900822eac58491391596326400e8b7f091e34041c3800b179e2edc3c281ed16ae377c0ac401d80822eac584913915a629d45688eb7159629fc30b800b179e2edc3c2800f003a2f243f6911b0ff24d2c00c81b702ee22c4093401d80822eac0058bb7179e06d4ab296f7084a2c2489c8ad314ea2b246a48ad118863adc5658d0114fe0e1c30b8785001e0834100801d1722169474894ef2732131403d806117821b94a348c7b09a601fa030d4b5248e124c21894ac80172f3c5db878500822cfc1bd835115962b245698c0714ea002c0c98039176e2f245d58613015e109412b8a7f0fda01840db83012122115c2d285ad01e9064e5db800b17922f3c3c28351159629fc0c98dcf16fd064e5848bb700162f245e7878500820d445658a7f0fda01840db87f922362b4c53a8ad11d6e2cfc1808bab024f109430b8785003a115c83d89590b1e485a005cbcf176e1e1402083511596340453f8b3f06020dec00784411202002c1138b7f1d66049c5928029037a083c811938316c2019c0c9412780822edc00582271d662dfc1038bcf0f0a0d445688a271596340464c8a7f167e0c041bd812716ae42e402dc7851c5a253c978902100b5089e2128207979e1e140208351159632645d58549001e01041a88ad314ea2eac5e7802f818a08ca005cbcf176e1e141a88acb1a022cfc584800b005e2c940b4822a805f002c5848bcf176e1e141a88acb1a020dec0938b571bbe00bc0accb7f15a2289c5658c9914fe2edca66894f0d1100be212800b96122f3c5db878500820d445698a75159235246038ad11d6e2b2c6808c9906f62cfc5d58d2b091e2e445bf802f2aca003c0ac80730016081a017c04117562f3c1068bb70f0a185c00e87b90602003c22080730b1e1cfc90b82271006306c27580bb04f200bc68f9238844f163c1808785029e0afc7c893851eed088e007881b0df608f41118226847b206c007847f079a084a0cac00f147e0c3c0f980ff1576335cb9b83550e4e57dc0ca422f870e44ba113c47f07ca0f34b8a853f097a1f84b4881a50af64ebc1b4422381920adc42e84b0843b206c00782c321d63a24039421180ca08448154215905e0faa109c6fb07c60efc20e4211835e4f5474042039036003c15a80728403003c15b807283e7003c214908e83e3003c9af81f91b1a52b404182cb1e6907b60078429147e0c3c7cd80ff08d1020e38088c5010506d6007830b00e5064e02d92f0824f003c1fd83e5079a2084013826505de55c427d4041808219a4b694041801e2974020412192ca445c49c4041801e424c020405b895e10ec53c805f242101060938669001e247c0908b7f176e2f2437380411782067cba4805b0325067e1698387033e2c22020cbb7179e1e143348121024e06cc02088d283670b4c1c383151611067e0c294f704cd04865db8bcf17921fb43c2866916fe0dec4698acb14fe326409080612dd6129a093c00f2126049c3348b7f179e2e445db8bc11d522f243f693f683272f3c0078acb159229fc47d911b16ae2c941c98bb0824f19a400781272202424c5e78bb70f0a19a4007891f17921b9c3f6817711a60d9c5d896f71be653348e541778dce2b2c5648a7f11f6446c5ab92db164905760218aca824f003c84981268273167c7cf4127979e0dec3348b7f17922e445db87ed0f0a234c5658a7f193204847f28060823b297400741138b3e32642de85bb222e28d447c8113094a088a089c8f90b3e326451a91170b7a24e46d8898d027d023649a808c81eb24d4063c08d01771a1c09b86b6811b25e45fb808d039502966a292a5146d02866098331007b1c3c166402f8d0a146a007c2f7005e003c759802f2cca) (ReplayFast.packedGroup 6 0x74007844112022edc59f8b2506e62dfc5e48301037a4b243738acb159229fc6808b6111f637f41fa871e80b73acc017837b003a2edc5928b7f2592167c06940558b3e06f43c686e7129a066a017c2f70032003c0178dad00810136376821b1b621f1a020c05b001e2474412804100a60074026805480b7003c48e801d18fa05446564055897e2f2459296f716fe2f04759859f03110136412800f123a059a020cf71001d00be0078019123a00bc026804107f610a451f830f03e6397c0298f5b216611dc17982711ed652e41d08006809b006400780ab00830074ab2402f85ee003c00c8dad003a2edc5c882d316fe0dcc25792ea803b007408e800f0032007441287a7260a0bd4020401d80aa0dec00c800f009a00745db802f262236b45bf910100b9015600c804d00be00bc5e08e3d05ee2edc3b98053003a2e442d2801900be2f0426782f70c022f2402d8df3066e0834b7b8abd17e25b0c02a827315160e1c424868f03c1013600e8b91003a0bdc5ef804d06f6006403080730b4a2edc59f8bc9060223e43738a3715960272039c00f003a36b40118b7f176e2eac5e081d714ad01765e486e705ee2d5c47d8ac902c1013600e8b91003a006402f80611756075c1a385a5009a38f402ac01900b637cc2d2805f17825bdc830404d801e0bd448e80551b5a01745bf8bb728e2013421893f902750186029801880bf003c1c982f50f42003c48e805f2d1232b202fc00f123a35ba009c013220e254202ec02f102a016c00782f5123a2284a0591fb28ca22d445c87091f7e0e24200826e80b7003c1c983fb085235b200ec00f00320bd400e88250f4e4c1408e8041801e24744128506803b00640078dad00b6010400e8019001e0154759921900ba2eac5db8b7f17823c5c2cf86e5251e326456588d306f60c7472f851d2e3d017600781bb123a118a02dc01d05ee2dfca668b092cc22f02020c00f0032016c6d6804080b7003c0c2839f0721010600c801d00aa0f0c5bf94cd161201745e0402fa126003a012c17d086211e200ec00f003236b45bf804105ee003c00c87a1123a00740dd8508803b3acc00782f50f42009400e80530b3e2edc5e48b3f005e23e4aec4053801e2474231882d08fd01063348b7f176e0064007804105ee0bd43d0802506f62c240b080651596326476c4041801e06ec1cf81108073537423b402f8dce1e2c2578518804b0e4c18a80151b450076007891d10a62054045401985ee002e020800b00320074ab28025084a0652012c01d00320104ab2830f03e62aec5e784bf164a2b6c5658c99001e0fec3c9800b175600945bf8eb30b3e123c7568b09093e0e540c683a70e7605fc66b4025803a00640209565061e07cc55d824b179e12fc5928adb15a2310c5658a95146a003c51f80e108521e4c0058bab043a2f2447c846f17823aa46088c190fd6074c161810f2cea34c40128364803b0064005804117562f3c007801d17821de4017842516fe3acc72c8acb15a232646808eb718862dfc5e0820d17562f3c00784410446163c5e48ea906d6054c13f8877183245645ab82a300be3ddc0c89070805f2f3c00780411756002c00c801d17821de422086132762163c5658ad115922b4c64c8eb71886352453a92c3172200bc5848e5f16ae5bdc47e803916fe167c07791171cd21af4052868702dd00e61018e65267e2f22017cbcf0b1e2f04106800f0882123c90b8b7f04062f247548c1904fe21dc8ac81ac803b0e4c0648be72dca20f42bc814f0fd612c200cc04100160064017801d007255945e78bc9164a2cfc1bd8adb15a210947598b7f15a629d45648c07144e3adc5658d011932003c3c980af06022eac220858f12ee287c02d8e690d7a04dc029849f09560d5481481af00ce349a029c4f90b821584033914a807300645e4837b167e01045d58bcf001e1104106803916fe3acc4688acb15a2326475b8c4300a62f0475487792baa3d9402fc58f0566456414d827f139a3ddc845973280a7002c00e8053090211fa02dc90d016d00e6212801d805e02bc00c8bc9167e0dec0208bab179e240401c801d164a559456d80d115a62e440eb8a751d9500e647c830117562dfc759859f02ae234402f8acb15922b4c64c9091166228dc6038d4914ea24d408a8279018d007600c8bc9167e0c041bd804117562f3c3c893b115962b445648ad31886301c53a801d17823aa455e95d51cda3d9422a85ad026e57e200ec0190016007415a402f86f62cfc0208bab179e2c2430b913915962b4c64c8d01130e00bc01c8b250b1e004408f842516fe3f9c81584ab0236425c6e9403980822eac584913915a2310c75b8acb1a02326430b8019167e002c3868bcf041a00e45bf8fe700ca40ac0d7828100b62f0475487791eca130c0e089a31352422cb99895c80b72c245bf80650df21e7411a80b51b02145c24f958280731094017c04117562c2489c8ac91a922b446218acb193200645e48b3f00162f3c695848f17222dfc0178b252aca566c5e0829f0df2230c61393c309720852017c041175644e45658b3f060200645e4909115a629d45688c430c2e0dec5e787910b1e485c0178bc11d522af40548f650b5a12b2017c04117562f3c00c800b22722b2c64c848f16fe163c3c88b3f15a629d45688a271a02185c1bd86f90f3a00741208737093e)) (q (ReplayFast.packedGroup 6 0xebc5db40a18012201473a4093a1da179202ac8c318b20d6c61390ed006e17a4a08826d2a41013e0058009002601545ea8bcf176e02845d5878b2db2184c5658ac914fe332c6809145180e47141da8b5701261e84011804f17923fac0f58b3f0dce0a9c9a284a316d60c0451b8955035e06dc07d893303a601149c74093801600245ea8bb7238a1e2c5e78b25001e06f492b92b712b205ac19683ed01262daa050c055126e004a04ec4d72d31024e049808d956a3e72045c3211c1228da02acbb700aa2f3c005802317922f543c588cf05fa2b2a02acbb7001600240098bd506e639d4004800b17aa2c948d18acb1996471453f92571f26256468081bd00aa2dac1f68713065a1c84034c4a302d50156004800b17aa2c948d18acb14fe107c5e48701179e214c3f587e10a0a332c92b91c51f2625744e98ad1128e06f42d88441210a00248d18acb14fe332c92b91c51f2624fc4c78959146a340436f81bd256e00440b58437041e41ec09f4039830600e2009c01305ed014e004859f0149010e00581188027002c009811916fe2edc0098043001201745e78b6516d5010e5db80430026014c02a837b00bf12fc1c3808316110156086805d00aa18442fb8b0900be2e42021cbb70026022c1bd84bf25b606cc00486512d7e2b2c021914527ca12bc13a40438016002432896bf1596033c72b8bcd2c3a09ec21d80432386200440180688117004c328805d0c1a015200cc3930031004e00982f680370a0c723401396fe2edc00d808d2cca0dec1b384bf002600640049219070e3acc02988cd1ae22b2c5688a7f19324514513808b012a253c388408b95f6397c5a440198032027400a40138016023400d837b2cca0e1c25f8367160e02740058bbf0dca1e2c1c38b071752395c75996d9159629fc02983451cbe06dc18e8b550026022a04ec1f906be10c46c6408d976e006c759805d0f1601564688acb1932340466592cb00aa22bc046409580120c7c18d8d0917d90156004805511a1023645686eb0119024e42983b6811b1ba481080a0811700247e7401b80360bda033c3f300ce46fa041c09b243e099a03fc01f12aa28f449985910946132427c401b80362dfa039c0091abd006e00d8bb6803b03fc7ce85148037007490c80730012183425788cd00362b2c45686eb0dd229fc64c8ccb087656e48e28c1280e7002c90c8e57177e1b9400dc60d119a35a45658ad1036e06fc53f8c990086289c4a7801b2b1d014e90c80cf00e601fc3728009243223346b88acb15a229fc64c8a2700a6253c8e1407f970e167406f40738016587472b8bbf0dca010c565829c80870024021405f97821b9400488cf159629fc6659145174613c48e28f9316ae25548458a3706020c1c59f8fa3022e47bc390405595962e8c029c009119a2b2c66591c514fe35c4278895521164bc41838fa32c623772020c92705ea0e4c012945528e207d4ad7956c807b017c466401d85ee2dfc3068041007a007443580530c4601fc7ff88d3159601cc8a280831696018402a408380820074029803d00fe3ffc4698acb193229fc0d08b2480e7002c64c8a7f00e62ed203fc8c310a61e841ad84c1033101ce0058b232d424382029cbb70012014c02e804111a22b2c5648c991996301c6a491c51f262e448808b3f20420c049b4823f0125014e02e8041007a5c347ff88d31596214c435880d00a60f147ce40538a0227b201ec60d00820074435803d0c4601747f4805311a2488c5658b4b101a0152029c01d008200f402e8623118621ac02987a1012a37d402d806191a2017e4068aca80bb002c5ea405b878e17a202ac3c7086901060209664807b2edc01e801d00a600247f48adf07b20fb45b5839f04c5014e7f48fff11a62b2c53f84af2dc500f60058fa72c3a002c01e835d00830dec01784be807b002c0048bb51cae1e2c0ae8160803b0bdc5bf800b00820dec029870110a608ec00e8bb515fa4b94032923d11a20f9c5658b4b19320b1491d8494803b0074029823b00820dec02a8b090e02230c004806506f623445658c99199634047c988bb05fe395401e805b0b4630342e0405580162c1c72b80651aaa0582029c23b001653341e740418016007411d804116e62bd45be8dcd15960bf48a28b7706162d0a020c0412e1a12fc7ff88d315960c2c0058053169645145da405394fe014c8a293eb161a2bc45b092b480a7002c5838133164501060d98052803b007417b403987f200e200ecb7f176e0074020837b06922c240118b25167e4b24624816880832dfc004837b176e2f248808b09167e1b9c180805a803b007417b8b7f00120154b8683492cca23445658d01199632640208f9316d62edc8808b0907da05c2020c00b00822ed202ad6650692014e027800e8083002c1a48b072d422da4b218065066900be49382f5072600941af401d802a1b1c00cc2f50f423692007c00b03850026004800b80160474017400b85ee002c00c800f003a424c017401d85ee014c00e8bb7164a01045e48301003a12fc47c805516fd010600e84bf16fe2f243c6819b0c220104584405b8c22019438c4041805e003c0c2805b0c1a010202dc78d001e06140cd804196560e541c8400b801e36b4005402f85ee003c0058dad00160104005800f1b5a3acc005805b003a00bcab2800f123a05b2017c02f06f6) (ReplayFast.packedGroup 6 0x133c03a83012baa11243a685a90b4e079474f8c47126a451c7a0409f82c2038c08682f50f4e027c0b284bb0972058c00a834111a22b2c5688ac915a6332c6218c0714ea2f045d58bc9167e0ed43bf83012baa11240588ab5106a12240b695f081633da405d80b082db12e461384bb28ee2ad41ff83d1004e11747644163873e187c0b6817f02c62f043f5877f02a505b63d38835072e1224766416582c2038c086809f0f4e036c1a088d115962b445648ad31996310c6038a7517822eac5e48b3f076a1dfc18095d508920a9c0b688b9075206bc0e48f3702ca0fc405d896282db0d044688acb19961cd43f588351ed22ad20b2cab507de009a06dc61f01b6364c99c409f85ea1e9c37d881322d6027c24484850976082c6139477072e003402483d1002a1174123410d96ae451456588cf11a2184c19540e382c204340b4816702ca10a41c982f50f4e005414c82472a6e038c0ce831702da1cb425d84b928ee0e5c00683d282db1e9c2e48d93106a46249a1873482d30c3c21483930f4e06ac244848528f236149a18c090e6a003425d839682cf1e9c37d881322d6122424284bb072e00349294165861e10a41c987a7118e397c70f8c9f272a34f42428f99106a0fe4b6b8f5b07a504365ab830307ce451456588d10be22f7c463834101360f5c80880570219027e37d8813013d058600782f682bf10a40c28667072a085a049c0930852013426c9628819b43bc066404d861e231c59b83891b210026004804c814b0024052415d80120e02080c0090399002e005810081d7002c07541598016104a0abc00b081d01d6004807482ab00245984153801239d203cc00900f105460048724829f002c15e414d801235c209fc00917e104ee004836e826f00246a241338012065a093c00b0739047600492f0823700246674119801258f208ac00b2b8d04460048c0a821f00246e2410d80123eea083c0091bc503fe005951681f70024a2c40f5801204fa078c00924810386004930c81bf00244ce40d380122b7a066c0091391032e0048a36818f002432340c58012192205cc00b175102a6005867e8147002c206408d8012240a045c009121101fe045801d29ba0ef403f400f801e2eda045c3ef003a420c1328ab5004d01061f7801d24a5003e00580410232013c5e0800b001e1dcc4678acb199602e45ea400f80160024020804f0026017406287730dca233c5658a7f1996037c8a28bab16ae0ed40668955001e0d1c5c8808d2b8e1c7c48281b7011502364ae8aa912aa25643b988cf159235245688c4315963404372886b0b621ee404685a51c1200741f7843724a6057c59f408d801228dc63d80cb02d5003e3b980cd119e2b2c66583b5228a2d5c3728a7f01be2b246038ad11886251c007808d01522c940638b3f0852231c18780a31b3a2f240e9884b2a21031e7c881e702a902a637281bd21bd023600580090dca1dcc4678acb14fe332c06f83b5019a007c518895d155228044e1895912aa45145688c43152a0234ae38bc91fd61c7c7b481b70892324a046c0090dca1dcc4678acb146e25cc5ab8ac9180e2b446218d0114fe21ac2d887b904b2031c59280a3167e023420894dd067e16cc2a881e5008a21347bd8938811b1dcc220808d08460cfc2d981e5008a41ec49c801d07de11f4270408d8f7221ac098802b28e221348058f6520f6023422240a38852231c59b80a328e202a2007c301001e2cfc30b80d19cbe2c22066c009101239d2007c301167e10a417f8773119e2b4462189470dca25644ae8c1b02d62aa423e9629164a003c0de90df08fa231c3b988cf15a2310c0668bf709a23c9468b81d3107a0d9480595a6819b1ee4463886b026200aca38884d20160554ad39290818f22c410780c7282d02a61c981a71c3e00dc383852102ca02a43f040c7837a07648a19523090624ca03fc3bf06d1010602e8041075e2f3a020c05d008203143b988cf159601a666580b88083004c49b8009018a1b943b980c70f7201a417a892700ba004c02089e315965d242f886011722540c5848269037206143338ce3019a2cfc78883d908222d5c2d9833f00f60794a4c844300ae009c197827713b6275461c89ef139638342d580f080831b943b98a7f1a0245145ab80cd161203845c8861b01a6540c706861915a22b24513804109fe01fa020cb091f1e4aec18081af00822cfa03fc0090dca21ac356895901a2470c51b830702d601fc25184c90a162642070c60501c25d22068c8b101a103860048ac91a922b4462186e50ee608342d286051396470c63d8e910602133c10f40df8012202c48282810e3d034e3358f9c81a341ec0db81d4819b249c06640cf9a024a1c7c782b88127186c463830f0712024a066c4c70371031e02e80c50ee6233c56582fd179103160278bc081531fac083406981520174027801320ea2b2c665806901730eb45b54069801241d45658a7f17822c940de8ce5179e35343f5914328de332c92b91c515a2310c4a38441126e3e4c0348c1b1722273c30d9085029a02dc2778e87073501a60048a7f037a450c3728ccb24ae47142d28f93146e01a44ac40b7924e51c444d889d0b265b3a054c05d009e02a2055cbc121be2cfcac9830103be30cc7298141065a08849d288491f2d02a67f48e3d20ea485456582fd1639013e005804f17aa))) (q (q (ReplayFast.packedGroup 6 0x2e00e806300360014356816110d6249c5e0800b17221694014813108c22c943c08017099e18044698ad115920de44a38a271886352459f8c751d3a01ec00a8b0902be01d2014cb910b4a2f043bf860111a62b2c5688ac91932251c5138c431a9231d474e8dc900f61a3c0148b7f1ab610fc02b818500c23ae4592839506f22cfa014cbc11722133c356886b014e01145848b25002b596400881dd0d621d3a005cbc100c6006c002877f001610b4046809f16fe48ac584400b97820584002801b00c61dfc493800b16fe167c014860d1b8e2b2c5848c991a02397c0c28061030e03bc7ac91170b762cfc59290b309420c041ec91270659002e5e0877f124e186c00584c7164a19aca1d8015106a0bcc5e480710dda2c2403f95030d8a1b645689173188620f43a48e53098a125c59f4045811e0114a3b866b011e20d401381c901f1029e4938629030a199ca3b943b216620a41798209006d027e34f817d013233ac0ad8595024a055a046c17d124e199c720971680ff11ec23b842905c101c64938185209642cc23b803721da116a005c9270f4e002a031c06305ed005633588352876249c37d947122e6164c01b825f0fc5002e30d943b05e619ac41a800b090a229444e8fb91cba01c436c86c125fe138c1648015092e11e4254824305c101c6a1d80db1c4612144528fb92df61b0469485e680df19ac6334063978201745ab91450efe45f201ac05d16ae2dfc5c891452891006e17b816100361e6437c8005006a24dc03783c9020a0da41e2806280df1e6462d806f006e0f1424a883505ce08c444e406f8f321be42c981490929018e29f8c2080c3249c0479477037100d6002805d16ae451456580351722493c49b8b7e806b01745ab91451596058400d87990df2001401a919b161100d6461862317ea37d402d401b85ee018400d800502c22f045bf8063006901a62fb810e806b00d4034805c80c72dfc5e086ad00e22f2403786ed164a1e040318b91220217dc4698ad11592310c6a494fd18f65af49ae81431d39018e3c08071179201745bf86ad10d6018c11d8b09005201940088acb15a22b4c6808a271886261c74594fd089201dc05f813526762fdc4b284c9220e05ac94340758852249c0c283951ece3f4c06a8475040a04ac9c9407190260f04109849480df023c3d39477078a20d42454063878e249c0c28ceb0b2a164c24a947729ba4632030c01b17822dfc02e82f716ae451401acacb00531dfc30688d2803b2f0402e8b6b07da1dfc08d401b926e0012005c813016d001617b8bab000a038c02e400597560174435800b000a3acc4688acb001b20345bf400582c2001400680610046002c3cc86f91d6623445658ccb00362dfc5e491011c920ecc04687fb06460a1421580ca8037230c6b0834f29ba074401883cb0035002e006802902c200143cc86f91dc600744688acb1996008c030947700c63da43f58035090a42b44618d6129ba41dc07b800a80c7018c01a8ab51069018e3cc86f9069e309c14f4061801a5592011c063157642aa00ec79917be0d045ab88c3178a036a006c161000a1e6437c886b001a3acc4688acb15922b4c64c8ccb180e352453a8b7f00463a141d9808d04720fc41ab8bc916ae1fac3fd92db03ee2cfc0378061003901be8808b91224600b60aa8119260d0076075801b9ac2537401b810506d20e842a080a8801b058400287990df23b8c1cb8019003623445658ac91996301c59f914516ae51dc55a8f690fd612142448c2700de073c0068411014e302200dc5f117be0d0428b839f02fe01c46fa80d8800b0bdc002801b00ba3acc05d401b803600140b0870d10d611045e08b7f00ba2eac59295651d6643343c0814d15962b445698153023632644a38c4314ea0a141ec8357003a2f24153928729fa068c60d908b212e273c8b8401b85ee00140b0870d17822dfc02e8bab1d6645a486690d7021e2d5c5658ac915a62dac64c8ccb152a08e46038a75024e0ecc14283d906ae00745e486ed0346503494389fb145a422c02985a12202006c59f81e5067e4e3c0a08423005a212c1278106803b21ac3dc92fd0a6e14e435a85bb0d02167c00e401b8852397c00d401d803a0da41dd83bf184e12d2002c00505ed01160b381e90219001604f8005178201745b58b2507da1e0408d4005813e00145ef88d115962b446658c43178201745d58b91164a55941da8781008a2f2415394fd00ea133c22491a503a601fc4b081a312aa0fc4069407f899e1a2c1c78f41161201ec7b3404595923524961837900822cfa002c5cb0882027c2d8816110d62f0402e8bab164a55943c088cf15962b445648ad30c26332c68089471886301c4c38a75076a01fc5e486ed089253f408f9593167e02ac1809657036202c494384c9008a001208fcbab00ba05842148e5f161200440b182291ed101fe02e8bc10f02233c5658ccb076a2b4c53a8ac9180e2b4451386130e1a21ac3dc86fb00fe3da41d2936d25fa564c29b8539210201ec08f84f90d022c24262861f0bcd058e0b181fd26d9058e1878260821b1e9c4098d3d090a309a04fc05d013e2eac071cb6b0c26043a05dc10f16d5027e02e816101c6043404f81e9017612e46138d3d00e902ee04f80e302c21e9c8b5807597be23445648c0715a2310c5e08bab17922e4459f86ed0efe) (ReplayFast.packedGroup 6 0x35245688c431a021c341068015280605ac0528001005f0704198803b1d390056774868f088d003600e8be91592301c00480270762110400a8b251722003459f959306020cec0448f63090d00360048b91002a2c9400e8be91596332c06f8ad118861de4013800f00160c3c214800d16fe0ed408885f712b200bc10d940321b100be41e974d0df63d1c1328494802b002c00e800f004e00245c8820d17d22b2c66580df15a2310c6808c990ef21c340068b7f022217dc00a940302a200664ae8959135205ac07886f1182607041984015ae9a008c21f400d926e002a004cbc10016009c017800907620074220877917d202845658ad11592332c75b89471886301c06f83b5001a2c94ac98b3f03be306c180833f13fa05042118f631eea460400a874e801b2fa45658ccb076a037c5648c0715a2310c68087790142003c386820d167e2564180813700322c2401c8b7f0c1a003201cc4c7007100661808c1b0ef2006400d40398b62083438680af006a104459f895d127e0c044d48975067e00fc0f281c11a4d00d60c2839f2e1250ea017cbc100160f1c01380090762007435684410ef22fa45658ad115922b4c6658c43180e261c06f802f164a2cfcac981df0602121c09d807b02823d8c729821b0e9e1bbc26281110052179c4aa89970be2188c499828700fa2c22017c01d17d22b2c66580df1592301c5688c431a021de400580270012003c386820d167e0c0409d802f004624dc5848b7f20560444014895d00320952017c00527cd00260048bc0804b167c7254009804e397c005800f003a1de45f48acb15a2332c62180df004a00bc1da80a1164a2c240048033918e150a004ca95000a3aa4adf8bc90436002418380ce805f002c00e8027004a2fa45658ccb01be340472f8937164a2c245bf806502220ed474589552116392a014c0df02220ed460d402597d22b2c66580df15a2310c64c8779118e397c214830f001e58a46ce83890126013423e81d321da2dfc26c8c1902220ed42f285f112b205ac006802509d206a2013c01d1782062c5f44025872610a470f804d0dfa0ff426c93d50939008e1cf83f6803b00145e7401b92ba25644d481c12a4624e200cc1e51eca0d0c0408ee8802b13cc43b400da1ae014a005c043000b00141bb82f7000a002c1bd8019097d002e17b800b000a0e1c25f96651612249c17a800506f6338c0dc8185055a040c2c987a7002618a42b793132ad9002e17b8005070e2c240068005097e002c5ef966506f6006c00a805d17822eac5bf9101179202543bf86ed02390056005800506f6599425f800d00360cf41b3801510261bec3d382f508520aa4a38809702f2363406e822d0e6d006e0b4801580ba2f0400e8baa801b0014005966506f6004c5ef9219119a2b2c5648d49176e01745e08bab17221b948a292c302022d5c020811480170bdc002800b2cca0dec493819e80170bdc0028ff5000a0decb328e5f0136002c006801506ce21ac25f8eb30036008c05c832b007a2dc2011c05d178200765ab914515960d8a00dc0e705ea1e9c04d88c708ca17bc00d82ad0af213642b590eb113e20d407e80488037231c04d84650bde0bd43d396291b56136401b80e52012048a00ac013001a3fd4002400d800a59941bd88c706ce026c8958e5f1cca15dc1568f3121d603a40058465074600dc0ac82f501fe3622005d66506f6487c25f40058036003400e8015000a017417b8b6b17222dfc59f8d53199a2f8a002c0150036003400e813905ee2e445bf8b3f0bee0014584843f010a08dc6e38a4d0bb2262427a822e800b017400d800d003a04e400a8b3f06022dfc17b8b910bee019c01383b102c2002c002806100462c945e487972eb2038456586f5004a1ff40894025999605549d38112802b009400e800d00ba0bdc00a8b6a804f003400e803505ed009600e800d02c2002c0028029124e0094013843102fa00cc01788c50f321be41d581ff00da42b46328c67016a00e443f8f08805300140b0800b004a01ba013c8c50f321be462d838327ba09f401b84db0aee526c370889b025220d2012c02f124e06141ca8fd3004e00cc2188097004a11d475c82f3025608640514027918a1e6437c8c5b006e04249ee859303fe136c44d9479106a01ac75c401d801a05840058005003a00a40228311004e0d4c02e80bb05ed009e00b80631dc61e6437c8c5b0c524ca40c0883518ce009c1488499029100a60b0800b000a3b8c37c80290f32014200ec00b02c23b8c0028927003a05f4034805700e21184216947708d901c60b0800500160074034806f85ee00341a988d1159605d402e4069924e3b8c37c8063037204bc1cb40638c521e6400b813d28761214711809080af1e640178050803b0584005801d0009014637c88c5184a22ec27e9078808b058400580051dc61be4014c66b072d007662d89270f3250ec09e90c4801b0bdc0b080050016006c00e8029008a08ec43588d11596003402e404580621e64311817b01320664a75801701ae04b49c9402982c21e6426688c30df2316c01b8a190ace0df498584e70052209c25e907880531e6444f83711a8500763cc88c30df2186c62c801d0d3e17a4a0889e70f321be4037401d853e1e6446184cd0ace316c30d8c590df20144a1d85e90d820522005c00b05ed00565c8806916fd)) (q (ReplayFast.packedGroup 5 0x20c0fc80130c36109c74382ad006e387c9ca82e909ba51542f29457015a1b3c2394007801e001c00e80190002230c00586ad08822c2459f80250f2218641808b7f119e0284039861b15962b245698ccb228a301c4c380df16ae306c4cb828700362c9400880168037002c00e8007001e2c240128b7f0c3600040278791119e2b2c8a28b57084e18643ce80551d362f2200bc0c100f617a417290ec801f0004005804f000e24dc11d88d115a6261c5648c07159634046658019078e007438688c30d5a11048a280df16122cfc5bf8b5700ca3f9c8158791060204ec014811107b2265c4ac8287002a269c05e81c100f6063c0c885ef067e137420883ff2d69001e000800b002e007400c8b3f0f220c0446780a100e62b2c6658a35228a037c5ab801f127e28c44c7800716fe167c3068ead1d2e392403c80f50aba000a003c427000e53740074017800a002c000804f1186188c06184dd00b65bec26f8329002e11644678acb228a006c5ab4017873e1e7417481c4800f188c0c288c3084e50ec263801729ba0ca4010825d00620f4c003810b2cea38d200dc3c7008d0066000804f003a051c0028459119e2b2c665914516ae00cc74b8bc8802b01940fd8076801f131c01a400180ba2f0400e877900020dec19b800b000a12fc1c28387001e00540688b910b4a00645db804b15962b44564836b1932310c6a48601099e111c74e8c7502661a3c03d81e10a222cdc37781d30e9e20f4423941f024237ea00cc7790dca1ffc0ae8ae301160c6c19380cc802b000400e877906f6002c02f81751596012a007c001070e12fc1bd800b000a003c5848117002a008c1b54015801600041bd800f097e0e1c5848117172200743bc8bb70dca1ffc0808acb227d003e0008387003a1de41bd800b16ae2c248a28acb0296012a000c001178100362598221010e449a004c68f0112180480e40018012009c1d8800f0e1a0074220877917d22b2c5688ac91996340451a8c43180e352406f800d01420ed401c895512b200545168b910b4a500c0b580a501f6032c015802f0002177459f4001800225640b5893f12ea25744d48c1b13fa2c2c0e080190036021c01d8d26805f00044ac816b12ba26a4386820d005d00ee01f91b1084500560068009003a2e445f48acb19960ed43bc80a101be306c00a801c807311041d88be91596332c1da87790142037c5688c43146a0cdc5c885a5183625544ac89fd137a28b401c8b25002a500c10d816b127203ec12d802b0842111c3468bf705a207744b7402b8b4a00ac34780ed0a26031201ccbe91596332c1da80df0ef20284007895d1352256460d85a51592) (q (ReplayFast.packedGroup 4 0x1e4289868d000500260028bcf001e2c9456d8acb1996037c006879301420ed449f898f18362b246a48c0715a2251c51a86df16ae001c5c885a50016180424d8011167e0c04065800917ee46c47ba81db010e08840799127091a031a008c185098e0e9a006c00b030a003c00380050d5a2f3c5c88b2515b61e4c36f8acb15a22b245ab8c991996251c6038d4900222cfc180813b0c0224dc8808b7f00263d64014823f17ee29948d88f7503b61a440064013800e2e445bf85f7220200145e7800f164a2b6c5648d490f26002c000855125ba0914a6e807b0fd656fc04e83c909c900460c283a7078251da007c00f0002001c002800b179e2c245c886052d622b2c5648c99199634048a28c071a92037c5ab92db167e119c18080850f223e3c0e58011126e3a44050849b12c500465c8860522022dfc7ac814525ba258a007c001000e013c0058185001e00145e78b3f17221e4418091490c0201cc5658ad11592332c51a91451d6e301c6a480df16ae00442d280a1093604fc60d801f12aa28c44c5800917ee3e448d88f75010e59dc079917b018d004664c8b910c0224dc011910116fe2f247ac823f0059003e3ce86f9000a231496d81f901920dfc5f38d8d209e320424894ad006e053c07f80ac800f001c1b3837b097e0004461800b028e) (ReplayFast.packedGroup 3 0xbdc02e801d0002599400183ed0f22046a001cb6b00030bdc02e80050002001c001837b179e2e4425f92db03164522001c007000a002c3568441001e000c5e78b0917222c9430296b10f262b2c5698ccb130e00245bf8029029a265c00a4009800a2f3c0038b9100062c24b588acb1996037c5698987159235245688a27128e003c59287930c0a002c3568441014224dc24d83b51d22306c4cb8bf702e60b446bd900100b20c9489380b3027d000e006800f000e00145e78b91164a169456d87930dbe2b2c0508c99199628d406f83b5003e24fc518898f00122dfc2fb923b250a3a5c60080f50646))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314595 : (runProg 6 (evenMask 217) (s2314595,get4 s2314595 0) p2314595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h58 h59 h63 h64 h90 h100 h105 h110 h122 h125 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u26 := (R (R (R Z4062 u63 63) u90 90) u127 127)
  have u36 := (R (R (R Z4112 u63 63) u100 100) u127 127)
  have good : Claims4 f s2314595 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2765,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z942,Z3611,Z942,Z942⟩,Z1522,(R u36 Z2231 36)⟩,⟨⟨Z480,Z2890,Z480,Z480⟩,⟨(R u6 Z1074 6),Z3778,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1647 1),Z2382⟩,⟨⟨Z618,Z3158,Z618,Z618⟩,⟨(R u57 (R u26 Z1220 26) 57),Z4027,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,(R u36 Z1824 36),(R u121 Z2525 121)⟩,⟨⟨Z778,Z3433,Z778,Z778⟩,⟨(R u26 Z1388 26),Z4123,(R u26 Z1388 26),(R u26 Z1388 26)⟩,Z2013,Z2656⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2787,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z973,Z3652,Z973,Z973⟩,(R Z1557 u63 63),Z2255⟩,⟨⟨Z516,Z2909,Z516,Z516⟩,⟨(R u7 Z1113 7),Z3817,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u36 Z1695 36),Z2419⟩,⟨⟨(R u70 Z664 70),Z3307,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u26 Z1274 26),Z4045,(R u26 Z1274 26),(R u26 Z1274 26)⟩,Z1890,(R Z2565 u58 58)⟩,⟨⟨(R u65 Z826 65),Z3483,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1419,Z4141,Z1419,Z1419⟩,(R u57 Z2072 57),Z2680⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2809,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z999,Z3706,Z999,Z999⟩,Z1587,(R Z2298 u46 46)⟩,⟨⟨Z552,(R u121 Z3029 121),Z552,Z552⟩,⟨(R u71 Z1150 71),Z3839,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1744 u66 66),(R u110 Z2463 110)⟩,⟨⟨(R u7 Z703 7),Z3328,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1345 u59 59),Z4077,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u110 (R u70 Z1940 70) 110),Z2604⟩,⟨⟨(R Z868 u2 2),Z3522,(R Z868 u2 2),(R Z868 u2 2)⟩,⟨Z1456,(R (R Z4157 u63 63) u127 127),Z1456,Z1456⟩,(R (R Z2143 u46 46) u58 58),Z2704⟩⟩,⟨⟨⟨(R u26 Z433 26),(R Z2853 u127 127),(R u26 Z433 26),(R u26 Z433 26)⟩,⟨Z1035,Z3739,Z1035,Z1035⟩,Z1622,(R u110 Z2362 110)⟩,⟨⟨Z580,Z3095,Z580,Z580⟩,⟨(R Z1187 u8 8),Z3875,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R (R Z1794 u67 67) u100 100),Z2486⟩,⟨⟨Z745,Z3382,Z745,Z745⟩,⟨Z1372,Z4096,Z1372,Z1372⟩,(R u7 Z1976 7),Z2639⟩,⟨⟨Z909,Z3572,Z909,Z909⟩,Z1485,Z2203,(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2770,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z949 u67 67),Z3616,(R Z949 u67 67),(R Z949 u67 67)⟩,(R Z1530 u90 90),Z2235⟩,⟨⟨Z493,Z2895,Z493,Z493⟩,⟨(R u70 Z1086 70),Z3784,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1655 1),Z2387⟩,⟨⟨(R Z627 u69 69),(R (R Z3183 u46 46) u58 58),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u57 Z1229 57),(R (R Z4031 u63 63) u127 127),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1860,(R u121 Z2532 121)⟩,⟨⟨(R Z787 u72 72),Z3439,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨Z1392,Z4127,Z1392,Z1392⟩,(R u36 Z2022 36),Z2660⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2792,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z978,Z3658,Z978,Z978⟩,Z1561,Z2262⟩,⟨⟨(R Z524 u67 67),(R u57 Z2924 57),(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u7 Z1122 7),Z3824,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1701,(R Z2432 u127 127)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),(R Z3311 u127 127),(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨(R u26 Z1283 26),Z4064,(R u26 Z1283 26),(R u26 Z1283 26)⟩,(R Z1901 u69 69),Z2571⟩,⟨⟨(R u65 Z835 65),Z3495,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R Z1423 u90 90),Z4145,(R Z1423 u90 90),(R Z1423 u90 90)⟩,(R u57 Z2080 57),Z2688⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2818,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1003,Z3712,Z1003,Z1003⟩,Z1604,Z2302⟩,⟨⟨Z556,(R Z3050 u127 127),Z556,Z556⟩,⟨(R u71 Z1156 71),Z3858,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u36 Z1749 36),Z2468⟩,⟨⟨(R u71 Z717 71),Z3337,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1349,Z4082,Z1349,Z1349⟩,(R u70 Z1947 70),(R Z2615 u59 59)⟩,⟨⟨Z884,Z3540,Z884,Z884⟩,⟨Z1466,(R (R Z4161 u63 63) u127 127),Z1466,Z1466⟩,(R (R Z2167 u105 105) u122 122),Z2722⟩⟩,⟨⟨⟨(R Z443 u2 2),(R Z2858 u127 127),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1043,Z3756,Z1043,Z1043⟩,Z1626,(R u110 Z2367 110)⟩,⟨⟨Z586,(R Z3099 u122 122),Z586,Z586⟩,⟨Z1194,Z3879,Z1194,Z1194⟩,(R u36 Z1800 36),(R u57 Z2496 57)⟩,⟨⟨Z752,Z3388,Z752,Z752⟩,⟨(R u26 Z1376 26),Z4100,(R u26 Z1376 26),(R u26 Z1376 26)⟩,(R u71 Z1988 71),Z2644⟩,⟨⟨(R Z919 u3 3),Z3578,(R Z919 u3 3),(R Z919 u3 3)⟩,(R u26 Z1492 26),(R Z2219 u105 105),(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z2778,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z954,Z3620,Z954,Z954⟩,Z1534,Z2239⟩,⟨⟨Z501,Z2900,Z501,Z501⟩,⟨(R u70 Z1095 70),Z3791,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1670 65),(R Z2406 u63 63)⟩,⟨⟨Z633,(R u110 Z3204 110),Z633,Z633⟩,⟨(R u121 Z1257 121),Z4037,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1874 u5 5),Z2547⟩,⟨⟨(R u1 Z795 1),Z3454,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1400,(R (R Z4131 u63 63) u127 127),Z1400,Z1400⟩,(R Z2035 u8 8),(R u36 Z2664 36)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2797,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z983,Z3670,Z983,Z983⟩,Z1566,(R Z2271 u100 100)⟩,⟨⟨Z528,(R u57 Z2928 57),Z528,Z528⟩,⟨(R u7 Z1129 7),Z3828,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1710,Z2442⟩,⟨⟨Z686,Z3317,Z686,Z686⟩,⟨(R (R u26 Z1293 26) u58 58),Z4069,(R (R u26 Z1293 26) u58 58),(R (R u26 Z1293 26) u58 58)⟩,(R u6 Z1912 6),Z2583⟩,⟨⟨(R u26 Z847 26),Z3508,(R u26 Z847 26),(R u26 Z847 26)⟩,⟨Z1428,Z4149,Z1428,Z1428⟩,Z2117,(R Z2696 u100 100)⟩⟩,⟨⟨⟨(R u65 Z408 65),(R Z2832 u63 63),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1019,Z3718,Z1019,Z1019⟩,(R Z1612 u64 64),Z2317⟩,⟨⟨Z563,(R (R (R Z3075 u58 58) u59 59) u64 64),Z563,Z563⟩,⟨Z1170,Z3862,Z1170,Z1170⟩,Z1758,(R u110 Z2472 110)⟩,⟨⟨(R u71 Z726 71),Z3352,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1354,Z4086,Z1354,Z1354⟩,Z1958,(R Z2620 u59 59)⟩,⟨⟨(R (R Z897 u66 66) u90 90),Z3547,(R (R Z897 u66 66) u90 90),(R (R Z897 u66 66) u90 90)⟩,⟨(R Z1477 u125 125),Z4165,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2188,Z2726⟩⟩,⟨⟨⟨Z460,(R Z2881 u64 64),Z460,Z460⟩,⟨(R Z1053 u69 69),Z3760,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1634,(R u110 Z2372 110)⟩,⟨⟨Z599,(R Z3104 u122 122),Z599,Z599⟩,⟨Z1202,Z4018,Z1202,Z1202⟩,(R u36 Z1804 36),(R u57 Z2503 57)⟩,⟨⟨(R Z761 u8 8),Z3412,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨Z1380,Z4115,Z1380,Z1380⟩,(R u71 Z1997 71),Z2648⟩,⟨⟨Z926,Z3591,Z926,Z926⟩,(R u26 Z1499 26),Z2223,Z2756⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2783,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z964,Z3632,Z964,Z964⟩,Z1539,(R u36 Z2243 36)⟩,⟨⟨Z507,Z2904,Z507,Z507⟩,⟨(R u70 Z1102 70),Z3806,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1682 65),Z2410⟩,⟨⟨(R u6 Z647 6),Z3303,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1263 u90 90),Z4041,(R Z1263 u90 90),(R Z1263 u90 90)⟩,Z1880,Z2557⟩,⟨⟨(R u1 Z811 1),Z3471,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1409,Z4135,Z1409,Z1409⟩,(R (R Z2060 u72 72) u100 100),Z2674⟩⟩,⟨⟨⟨Z368,Z2804,Z368,Z368⟩,⟨Z992,Z3682,Z992,Z992⟩,(R Z1583 u127 127),Z2276⟩,⟨⟨Z538,(R u121 Z2943 121),Z538,Z538⟩,⟨(R u71 Z1142 71),Z3832,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1727,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u7 Z695 7),Z3321,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1336,Z4073,Z1336,Z1336⟩,(R u6 Z1924 6),(R Z2591 u122 122)⟩,⟨⟨(R u26 Z856 26),Z3514,(R u26 Z856 26),(R u26 Z856 26)⟩,⟨Z1450,Z4153,Z1450,Z1450⟩,Z2132,Z2700⟩⟩,⟨⟨⟨(R u26 Z424 26),Z2838,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R Z1028 u5 5),Z3724,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1618,(R u110 Z2358 110)⟩,⟨⟨Z576,Z3085,Z576,Z576⟩,⟨Z1178,Z3868,Z1178,Z1178⟩,Z1783,(R u110 Z2476 110)⟩,⟨⟨(R u71 Z732 71),Z3375,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1365,Z4091,Z1365,Z1365⟩,(R u7 Z1968 7),Z2626⟩,⟨⟨Z902,Z3566,Z902,Z902⟩,Z1481,(R Z2194 u59 59),Z2736⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),(R Z2885 u64 64),(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,⟨(R u6 Z1063 6),Z3764,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1638,(R u110 Z2378 110)⟩,⟨⟨Z610,(R u57 Z3122 57),Z610,Z610⟩,⟨(R Z1212 u72 72),Z4023,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u36 Z1820 36),(R u121 Z2516 121)⟩,⟨⟨Z771,Z3424,Z771,Z771⟩,⟨Z1384,Z4119,Z1384,Z1384⟩,(R u71 Z2003 71),Z2652⟩,⟨⟨Z933,Z3602,Z933,Z933⟩,Z1510,Z2227,Z2760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2766,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z945 u67 67),Z3613,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1523,(R u36 Z2232 36)⟩,⟨⟨Z481,Z2891,Z481,Z481⟩,⟨(R u6 Z1076 6),Z3780,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1649 1),Z2383⟩,⟨⟨Z619,(R (R (R Z3179 u46 46) u58 58) u64 64),Z619,Z619⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4028,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,(R u36 Z1825 36),(R u121 Z2528 121)⟩,⟨⟨Z781,Z3434,Z781,Z781⟩,⟨(R u26 Z1389 26),Z4124,(R u26 Z1389 26),(R u26 Z1389 26)⟩,(R u36 Z2016 36),(R u36 Z2657 36)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2788,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z975,Z3653,Z975,Z975⟩,(R Z1558 u63 63),Z2256⟩,⟨⟨Z519,Z2910,Z519,Z519⟩,⟨(R u7 Z1116 7),Z3818,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u36 Z1696 36),Z2421⟩,⟨⟨(R u70 Z667 70),Z3308,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u26 Z1275 26),Z4046,(R u26 Z1275 26),(R u26 Z1275 26)⟩,Z1892,(R Z2567 u58 58)⟩,⟨⟨(R u65 Z830 65),Z3488,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1420,Z4142,Z1420,Z1420⟩,(R u57 Z2074 57),Z2682⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2810,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1000,Z3707,Z1000,Z1000⟩,Z1589,(R Z2299 u46 46)⟩,⟨⟨Z553,(R u121 Z3039 121),Z553,Z553⟩,⟨(R u71 Z1152 71),Z3840,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1745 u66 66) u100 100),(R u110 Z2464 110)⟩,⟨⟨(R u7 Z704 7),Z3331,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1346 u59 59),Z4079,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1941 70),Z2606⟩,⟨⟨Z872,Z3524,Z872,Z872⟩,⟨Z1457,Z4158,Z1457,Z1457⟩,(R u110 Z2154 110),Z2712⟩⟩,⟨⟨⟨Z434,(R Z2854 u127 127),Z434,Z434⟩,⟨Z1037,Z3750,Z1037,Z1037⟩,Z1623,(R u110 Z2363 110)⟩,⟨⟨Z581,Z3096,Z581,Z581⟩,⟨Z1190,Z3876,Z1190,Z1190⟩,(R (R Z1795 u67 67) u100 100),Z2488⟩,⟨⟨Z746,Z3384,Z746,Z746⟩,⟨Z1373,Z4097,Z1373,Z1373⟩,(R u7 Z1977 7),Z2641⟩,⟨⟨Z911,Z3574,Z911,Z911⟩,(R u26 Z1486 26),Z2214,(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2771,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z950 u67 67),Z3617,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1531,Z2236⟩,⟨⟨(R Z495 u3 3),Z2896,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u70 Z1089 70),Z3786,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1656 1),Z2389⟩,⟨⟨(R Z628 u69 69),(R (R (R Z3184 u46 46) u58 58) u64 64),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u57 Z1231 57),Z4033,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1863,Z2537⟩,⟨⟨(R Z789 u72 72),Z3441,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨Z1393,Z4128,Z1393,Z1393⟩,(R u36 Z2023 36),(R u36 Z2661 36)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2793,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z979,Z3660,Z979,Z979⟩,Z1562,Z2265⟩,⟨⟨(R Z525 u67 67),(R u57 Z2925 57),(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R u7 Z1124 7),Z3825,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u36 Z1704 36),(R Z2433 u127 127)⟩,⟨⟨(R u70 Z676 70),(R Z3313 u127 127),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u26 Z1286 26),Z4066,(R u26 Z1286 26),(R u26 Z1286 26)⟩,(R Z1902 u69 69),Z2573⟩,⟨⟨(R u65 Z837 65),Z3498,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R Z1424 u90 90),(R (R Z4146 u63 63) u127 127),(R Z1424 u90 90),(R Z1424 u90 90)⟩,(R u57 Z2081 57),Z2691⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2819,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1004,Z3713,Z1004,Z1004⟩,Z1608,(R u110 Z2304 110)⟩,⟨⟨Z559,Z3052,Z559,Z559⟩,⟨Z1158,Z3859,Z1158,Z1158⟩,(R u36 Z1751 36),Z2469⟩,⟨⟨(R u71 Z720 71),Z3339,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1350,Z4083,Z1350,Z1350⟩,(R u110 (R u70 Z1949 70) 110),(R Z2616 u59 59)⟩,⟨⟨(R (R Z892 u66 66) u90 90),Z3542,(R (R Z892 u66 66) u90 90),(R (R Z892 u66 66) u90 90)⟩,⟨Z1468,Z4162,Z1468,Z1468⟩,Z2170,Z2723⟩⟩,⟨⟨⟨Z448,Z2859,Z448,Z448⟩,⟨Z1045,Z3757,Z1045,Z1045⟩,Z1628,(R u110 Z2368 110)⟩,⟨⟨Z590,(R Z3100 u122 122),Z590,Z590⟩,⟨Z1196,Z3881,Z1196,Z1196⟩,(R u36 Z1801 36),(R u57 Z2497 57)⟩,⟨⟨Z755,Z3390,Z755,Z755⟩,⟨(R u26 Z1377 26),(R (R Z4101 u63 63) u127 127),(R u26 Z1377 26),(R u26 Z1377 26)⟩,(R u71 Z1991 71),Z2645⟩,⟨⟨(R Z921 u3 3),Z3579,(R Z921 u3 3),(R Z921 u3 3)⟩,(R u26 Z1493 26),(R Z2220 u105 105),Z2753⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2780,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z955,Z3621,Z955,Z955⟩,Z1535,(R u36 Z2240 36)⟩,⟨⟨Z503,Z2901,Z503,Z503⟩,⟨(R u70 Z1097 70),Z3792,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1673 65),(R Z2407 u63 63)⟩,⟨⟨(R u6 Z635 6),(R (R Z3206 u122 122) u125 125),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u121 Z1258 121),Z4038,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1875 u5 5),Z2548⟩,⟨⟨(R u1 Z798 1),Z3456,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1406,Z4132,Z1406,Z1406⟩,Z2045,Z2665⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2800,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z987,Z3674,Z987,Z987⟩,Z1571,(R Z2273 u100 100)⟩,⟨⟨Z529,(R (R (R u57 Z2929 57) u58 58) u59 59),Z529,Z529⟩,⟨(R u7 Z1130 7),Z3829,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1718 u2 2),Z2444⟩,⟨⟨(R u7 Z688 7),Z3318,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R u26 Z1294 26) u58 58),Z4070,(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,(R u6 Z1915 6),Z2586⟩,⟨⟨Z849,Z3509,Z849,Z849⟩,⟨Z1431,Z4150,Z1431,Z1431⟩,Z2119,(R Z2697 u100 100)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z2833,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1022,Z3719,Z1022,Z1022⟩,(R Z1613 u64 64),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z569,(R (R Z3076 u58 58) u59 59),Z569,Z569⟩,⟨Z1172,Z3863,Z1172,Z1172⟩,Z1760,(R u110 Z2473 110)⟩,⟨⟨(R u71 Z727 71),Z3353,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1356,Z4087,Z1356,Z1356⟩,(R u7 Z1962 7),Z2623⟩,⟨⟨Z898,Z3550,Z898,Z898⟩,⟨(R Z1478 u125 125),(R (R Z4166 u63 63) u127 127),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2191 u59 59),Z2729⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z2882,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,⟨(R Z1054 u69 69),Z3761,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1635,(R u110 Z2374 110)⟩,⟨⟨(R Z601 u5 5),(R u57 Z3110 57),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1204,Z4019,Z1204,Z1204⟩,(R u36 Z1806 36),(R u57 Z2505 57)⟩,⟨⟨(R Z763 u8 8),Z3415,(R Z763 u8 8),(R Z763 u8 8)⟩,⟨Z1381,Z4116,Z1381,Z1381⟩,(R u71 Z1999 71),Z2649⟩,⟨⟨Z928,Z3593,Z928,Z928⟩,(R u26 Z1500 26),Z2224,Z2757⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z2784,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z965,Z3635,Z965,Z965⟩,Z1540,Z2250⟩,⟨⟨Z510,Z2906,Z510,Z510⟩,⟨(R u70 Z1103 70),Z3810,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1685 65),Z2412⟩,⟨⟨(R u6 Z650 6),Z3304,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u26 Z1270 26),Z4042,(R u26 Z1270 26),(R u26 Z1270 26)⟩,Z1883,Z2560⟩,⟨⟨Z814,Z3472,Z814,Z814⟩,⟨Z1410,Z4136,Z1410,Z1410⟩,(R (R Z2063 u72 72) u100 100),Z2675⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2805,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z995,Z3684,Z995,Z995⟩,(R Z1584 u127 127),Z2289⟩,⟨⟨Z544,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),Z544,Z544⟩,⟨(R u71 Z1144 71),Z3833,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1736,(R Z2460 u64 64)⟩,⟨⟨(R u7 Z697 7),Z3323,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1339,Z4074,Z1339,Z1339⟩,(R Z1926 u46 46),(R Z2592 u122 122)⟩,⟨⟨Z858,Z3515,Z858,Z858⟩,⟨Z1451,Z4154,Z1451,Z1451⟩,(R (R Z2138 u46 46) u58 58),Z2701⟩⟩,⟨⟨⟨(R u26 Z427 26),Z2839,(R u26 Z427 26),(R u26 Z427 26)⟩,⟨(R Z1029 u5 5),Z3733,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1619,(R u110 Z2359 110)⟩,⟨⟨Z577,Z3086,Z577,Z577⟩,⟨Z1181,Z3871,Z1181,Z1181⟩,Z1784,(R u110 Z2477 110)⟩,⟨⟨Z735,Z3376,Z735,Z735⟩,⟨Z1369,Z4092,Z1369,Z1369⟩,(R u7 Z1971 7),Z2629⟩,⟨⟨Z903,Z3568,Z903,Z903⟩,(R u26 Z1482 26),(R Z2195 u59 59),Z2738⟩⟩,⟨⟨⟨Z474,Z2886,Z474,Z474⟩,⟨(R u6 Z1069 6),Z3773,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1639,(R u110 Z2379 110)⟩,⟨⟨Z612,(R u57 Z3123 57),Z612,Z612⟩,⟨(R Z1213 u72 72),Z4024,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R u36 Z1821 36),(R u121 Z2519 121)⟩,⟨⟨Z772,Z3425,Z772,Z772⟩,⟨Z1385,Z4120,Z1385,Z1385⟩,(R u71 Z2004 71),(R u36 Z2653 36)⟩,⟨⟨Z935,Z3606,Z935,Z935⟩,Z1511,(R u36 Z2228 36),Z2761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2767,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z947 u67 67),Z3614,(R Z947 u67 67),(R Z947 u67 67)⟩,(R Z1528 u90 90),Z2233⟩,⟨⟨Z484,Z2892,Z484,Z484⟩,⟨(R u6 Z1077 6),Z3782,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1650 1),Z2384⟩,⟨⟨Z622,(R (R Z3180 u58 58) u64 64),Z622,Z622⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4029,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,Z1852,(R u121 Z2529 121)⟩,⟨⟨Z784,Z3436,Z784,Z784⟩,⟨(R u26 Z1390 26),Z4125,(R u26 Z1390 26),(R u26 Z1390 26)⟩,(R u36 Z2017 36),Z2658⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2790,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z976,Z3654,Z976,Z976⟩,(R Z1559 u63 63),Z2259⟩,⟨⟨(R Z521 u67 67),Z2911,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u7 Z1118 7),Z3821,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1698,(R Z2429 u127 127)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3309,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨(R u26 Z1277 26),(R (R Z4047 u63 63) u127 127),(R u26 Z1277 26),(R u26 Z1277 26)⟩,Z1895,Z2568⟩,⟨⟨(R u65 Z832 65),Z3489,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1421,Z4143,Z1421,Z1421⟩,(R u57 Z2076 57),Z2684⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2812,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1001,Z3708,Z1001,Z1001⟩,Z1590,(R Z2300 u46 46)⟩,⟨⟨Z554,(R u121 Z3040 121),Z554,Z554⟩,⟨(R u71 Z1153 71),Z3841,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1746,(R u110 Z2465 110)⟩,⟨⟨(R u7 Z706 7),Z3333,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1347 u59 59),Z4080,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1944 70),Z2607⟩,⟨⟨Z875,Z3531,Z875,Z875⟩,⟨Z1460,Z4159,Z1460,Z1460⟩,(R u110 Z2156 110),Z2713⟩⟩,⟨⟨⟨(R u26 Z437 26),(R Z2856 u127 127),(R u26 Z437 26),(R u26 Z437 26)⟩,⟨Z1039,Z3752,Z1039,Z1039⟩,Z1624,(R u110 Z2365 110)⟩,⟨⟨Z583,Z3097,Z583,Z583⟩,⟨Z1191,Z3877,Z1191,Z1191⟩,(R (R Z1796 u67 67) u100 100),(R u57 Z2490 57)⟩,⟨⟨Z749,Z3385,Z749,Z749⟩,⟨Z1374,Z4098,Z1374,Z1374⟩,(R u7 Z1978 7),Z2642⟩,⟨⟨Z913,Z3575,Z913,Z913⟩,(R u26 Z1487 26),(R Z2217 u105 105),(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2776,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z951,Z3618,Z951,Z951⟩,(R Z1532 u90 90),(R u36 Z2237 36)⟩,⟨⟨(R Z496 u3 3),Z2897,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u70 Z1091 70),Z3787,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1659 1),Z2393⟩,⟨⟨(R Z630 u69 69),(R u110 Z3198 110),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u57 Z1235 57),Z4034,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1866,Z2541⟩,⟨⟨(R Z791 u72 72),Z3445,(R Z791 u72 72),(R Z791 u72 72)⟩,⟨Z1394,Z4129,Z1394,Z1394⟩,Z2025,Z2662⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2794,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z980,Z3661,Z980,Z980⟩,Z1563,Z2268⟩,⟨⟨(R Z526 u67 67),(R u57 Z2926 57),(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u7 Z1126 7),Z3826,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u36 Z1705 36),Z2435⟩,⟨⟨(R u110 (R u70 Z677 70) 110),(R Z3314 u127 127),(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨(R (R u26 Z1291 26) u58 58),Z4067,(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩,Z1905,Z2577⟩,⟨⟨Z840,Z3500,Z840,Z840⟩,⟨(R Z1425 u90 90),Z4147,(R Z1425 u90 90),(R Z1425 u90 90)⟩,(R u57 Z2083 57),(R Z2694 u100 100)⟩⟩,⟨⟨⟨(R u65 Z402 65),(R Z2830 u63 63),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1013,Z3715,Z1013,Z1013⟩,(R Z1609 u64 64),(R u110 Z2306 110)⟩,⟨⟨Z560,(R (R (R Z3073 u58 58) u59 59) u64 64),Z560,Z560⟩,⟨Z1163,Z3860,Z1163,Z1163⟩,(R u36 Z1752 36),Z2470⟩,⟨⟨(R u71 Z721 71),Z3341,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1351,Z4084,Z1351,Z1351⟩,(R u70 Z1950 70),(R Z2618 u59 59)⟩,⟨⟨(R (R Z895 u66 66) u90 90),Z3545,(R (R Z895 u66 66) u90 90),(R (R Z895 u66 66) u90 90)⟩,⟨Z1471,Z4163,Z1471,Z1471⟩,Z2183,Z2724⟩⟩,⟨⟨⟨Z451,Z2862,Z451,Z451⟩,⟨Z1048,Z3758,Z1048,Z1048⟩,Z1631,(R u110 Z2369 110)⟩,⟨⟨Z593,(R Z3101 u122 122),Z593,Z593⟩,⟨Z1198,Z4015,Z1198,Z1198⟩,(R u36 Z1802 36),(R u57 Z2499 57)⟩,⟨⟨Z758,Z3401,Z758,Z758⟩,⟨(R u26 Z1378 26),Z4113,(R u26 Z1378 26),(R u26 Z1378 26)⟩,(R u71 Z1993 71),Z2646⟩,⟨⟨(R Z924 u3 3),Z3583,(R Z924 u3 3),(R Z924 u3 3)⟩,(R u26 Z1494 26),Z2221,Z2754⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z2781,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z957,Z3627,Z957,Z957⟩,Z1536,(R u36 Z2241 36)⟩,⟨⟨Z504,Z2902,Z504,Z504⟩,⟨(R u70 Z1099 70),Z3803,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1676 65),(R Z2408 u63 63)⟩,⟨⟨(R u6 Z638 6),Z3301,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u121 Z1260 121),Z4039,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1876 u5 5),Z2551⟩,⟨⟨(R u1 Z804 1),Z3469,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1407,Z4133,Z1407,Z1407⟩,Z2051,(R u36 Z2666 36)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2801,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z988,Z3677,Z988,Z988⟩,Z1572,(R Z2274 u100 100)⟩,⟨⟨Z531,(R u121 Z2936 121),Z531,Z531⟩,⟨Z1132,Z3830,Z1132,Z1132⟩,Z1724,(R (R Z2456 u46 46) u64 64)⟩,⟨⟨(R u7 Z691 7),Z3319,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R u26 Z1295 26) u58 58),Z4071,(R (R u26 Z1295 26) u58 58),(R (R u26 Z1295 26) u58 58)⟩,(R u6 Z1918 6),(R Z2588 u122 122)⟩,⟨⟨(R u26 Z850 26),Z3510,(R u26 Z850 26),(R u26 Z850 26)⟩,⟨Z1432,Z4151,Z1432,Z1432⟩,Z2121,(R Z2698 u100 100)⟩⟩,⟨⟨⟨(R Z417 u105 105),Z2835,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R Z1025 u5 5),Z3721,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1615,(R u110 Z2356 110)⟩,⟨⟨Z574,(R (R Z3078 u58 58) u64 64),Z574,Z574⟩,⟨Z1174,Z3864,Z1174,Z1174⟩,Z1763,(R u110 Z2474 110)⟩,⟨⟨(R u71 Z729 71),Z3372,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1359,Z4088,Z1359,Z1359⟩,(R u7 Z1965 7),Z2624⟩,⟨⟨Z899,Z3563,Z899,Z899⟩,⟨(R Z1479 u125 125),(R (R Z4167 u63 63) u127 127),(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2192,Z2730⟩⟩,⟨⟨⟨(R Z469 u66 66),(R Z2883 u64 64),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R Z1056 u69 69),Z3762,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1636,(R u110 Z2376 110)⟩,⟨⟨(R Z602 u5 5),(R u57 Z3111 57),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1207,Z4021,Z1207,Z1207⟩,(R u36 Z1809 36),(R u57 Z2506 57)⟩,⟨⟨Z768,Z3417,Z768,Z768⟩,⟨Z1382,Z4117,Z1382,Z1382⟩,(R u71 Z2000 71),(R u36 Z2650 36)⟩,⟨⟨Z929,Z3596,Z929,Z929⟩,Z1505,(R u36 Z2225 36),Z2758⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z2785,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z967,Z3645,Z967,Z967⟩,Z1545,Z2252⟩,⟨⟨Z512,Z2907,Z512,Z512⟩,⟨Z1105,Z3811,Z1105,Z1105⟩,(R Z1687 u105 105),Z2413⟩,⟨⟨(R Z656 u46 46),Z3305,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨(R u26 Z1271 26),Z4043,(R u26 Z1271 26),(R u26 Z1271 26)⟩,Z1886,(R Z2562 u58 58)⟩,⟨⟨(R u65 Z821 65),Z3473,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1411,(R (R Z4139 u63 63) u127 127),Z1411,Z1411⟩,(R u57 Z2067 57),Z2677⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2806,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z997,Z3696,Z997,Z997⟩,(R Z1585 u127 127),Z2294⟩,⟨⟨Z550,(R u121 Z3027 121),Z550,Z550⟩,⟨(R u71 Z1146 71),Z3835,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1741 u66 66) u100 100),(R (R Z2461 u46 46) u64 64)⟩,⟨⟨(R u7 Z700 7),Z3325,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1343,Z4075,Z1343,Z1343⟩,(R u70 Z1935 70),(R Z2593 u122 122)⟩,⟨⟨(R u26 Z860 26),Z3517,(R u26 Z860 26),(R u26 Z860 26)⟩,⟨Z1453,Z4155,Z1453,Z1453⟩,(R (R Z2140 u46 46) u58 58),Z2702⟩⟩,⟨⟨⟨Z428,Z2844,Z428,Z428⟩,⟨Z1032,Z3735,Z1032,Z1032⟩,Z1620,(R u110 Z2360 110)⟩,⟨⟨Z578,Z3087,Z578,Z578⟩,⟨(R Z1184 u8 8),Z3873,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1786,Z2479⟩,⟨⟨Z739,Z3378,Z739,Z739⟩,⟨Z1370,Z4093,Z1370,Z1370⟩,(R u7 Z1973 7),Z2630⟩,⟨⟨Z905,Z3569,Z905,Z905⟩,Z1483,(R Z2196 u59 59),Z2742⟩⟩,⟨⟨⟨Z477,Z2887,Z477,Z477⟩,⟨(R u6 Z1071 6),Z3775,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1640,(R u110 Z2380 110)⟩,⟨⟨Z613,(R u57 Z3124 57),Z613,Z613⟩,⟨(R Z1214 u72 72),Z4025,(R Z1214 u72 72),(R Z1214 u72 72)⟩,(R u36 Z1822 36),(R u121 Z2522 121)⟩,⟨⟨Z775,Z3427,Z775,Z775⟩,⟨(R u26 Z1386 26),Z4121,(R u26 Z1386 26),(R u26 Z1386 26)⟩,Z2005,Z2654⟩,⟨⟨Z937,Z3608,Z937,Z937⟩,Z1516,Z2229,Z2762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z2768,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z948 u67 67),Z3615,(R Z948 u67 67),(R Z948 u67 67)⟩,(R Z1529 u90 90),(R u36 Z2234 36)⟩,⟨⟨Z490,Z2894,Z490,Z490⟩,⟨Z1079,Z3783,Z1079,Z1079⟩,(R u1 Z1653 1),Z2386⟩,⟨⟨Z625,(R (R (R Z3181 u46 46) u58 58) u64 64),Z625,Z625⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4030,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,Z1857,(R u121 Z2531 121)⟩,⟨⟨(R Z786 u72 72),Z3437,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨(R u26 Z1391 26),Z4126,(R u26 Z1391 26),(R u26 Z1391 26)⟩,Z2019,(R u36 Z2659 36)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2791,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z977,Z3656,Z977,Z977⟩,(R Z1560 u63 63),Z2261⟩,⟨⟨(R Z522 u67 67),(R u57 Z2923 57),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u7 Z1120 7),Z3823,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1699,(R Z2431 u127 127)⟩,⟨⟨(R u70 Z670 70),Z3310,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u26 Z1280 26),Z4063,(R u26 Z1280 26),(R u26 Z1280 26)⟩,(R Z1900 u69 69),Z2570⟩,⟨⟨(R u65 Z834 65),Z3491,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R Z1422 u90 90),Z4144,(R Z1422 u90 90),(R Z1422 u90 90)⟩,(R u57 Z2078 57),Z2686⟩⟩,⟨⟨⟨Z391,Z2813,Z391,Z391⟩,⟨Z1002,Z3710,Z1002,Z1002⟩,Z1595,(R Z2301 u46 46)⟩,⟨⟨Z555,(R u121 Z3041 121),Z555,Z555⟩,⟨(R u71 Z1155 71),Z3854,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u36 Z1748 36),Z2466⟩,⟨⟨(R u71 Z714 71),Z3335,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1348 u59 59),Z4081,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u110 (R u70 Z1946 70) 110),Z2613⟩,⟨⟨Z878,Z3539,Z878,Z878⟩,⟨Z1465,Z4160,Z1465,Z1465⟩,(R u110 Z2161 110),Z2721⟩⟩,⟨⟨⟨(R u26 Z440 26),(R Z2857 u127 127),(R u26 Z440 26),(R u26 Z440 26)⟩,⟨Z1041,Z3754,Z1041,Z1041⟩,Z1625,(R u110 Z2366 110)⟩,⟨⟨Z584,Z3098,Z584,Z584⟩,⟨Z1193,Z3878,Z1193,Z1193⟩,(R (R Z1797 u67 67) u100 100),(R u57 Z2493 57)⟩,⟨⟨Z751,Z3386,Z751,Z751⟩,⟨Z1375,Z4099,Z1375,Z1375⟩,Z1979,Z2643⟩,⟨⟨Z916,Z3577,Z916,Z916⟩,(R u26 Z1488 26),(R Z2218 u105 105),(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨Z141,Z2777,Z141,Z141⟩,⟨Z952,Z3619,Z952,Z952⟩,(R Z1533 u90 90),(R u36 Z2238 36)⟩,⟨⟨(R Z500 u3 3),Z2898,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u70 Z1093 70),Z3789,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1661,Z2395⟩,⟨⟨(R Z631 u69 69),(R u110 Z3200 110),(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u121 Z1255 121),Z4035,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1869,Z2545⟩,⟨⟨Z792,Z3446,Z792,Z792⟩,⟨Z1395,Z4130,Z1395,Z1395⟩,(R u36 Z2028 36),(R u36 Z2663 36)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2796,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z982,Z3666,Z982,Z982⟩,Z1565,(R Z2270 u100 100)⟩,⟨⟨Z527,(R u57 Z2927 57),Z527,Z527⟩,⟨(R u7 Z1127 7),Z3827,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u36 Z1707 36),Z2440⟩,⟨⟨(R u110 (R u70 Z679 70) 110),(R Z3315 u127 127),(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨(R (R u26 Z1292 26) u58 58),Z4068,(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩,(R u6 Z1909 6),Z2579⟩,⟨⟨Z845,Z3501,Z845,Z845⟩,⟨(R Z1427 u90 90),Z4148,(R Z1427 u90 90),(R Z1427 u90 90)⟩,Z2086,Z2695⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z2831 u63 63),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1017,Z3716,Z1017,Z1017⟩,(R Z1610 u64 64),(R u110 Z2311 110)⟩,⟨⟨Z562,(R (R (R Z3074 u58 58) u59 59) u64 64),Z562,Z562⟩,⟨Z1168,Z3861,Z1168,Z1168⟩,(R u36 Z1754 36),Z2471⟩,⟨⟨(R u71 Z723 71),Z3351,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1353,Z4085,Z1353,Z1353⟩,(R u110 (R u70 Z1951 70) 110),(R Z2619 u59 59)⟩,⟨⟨(R (R Z896 u66 66) u90 90),Z3546,(R (R Z896 u66 66) u90 90),(R (R Z896 u66 66) u90 90)⟩,⟨(R Z1476 u125 125),(R (R Z4164 u63 63) u127 127),(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2185,Z2725⟩⟩,⟨⟨⟨Z454,(R Z2880 u64 64),Z454,Z454⟩,⟨(R Z1051 u69 69),Z3759,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1632,(R u110 Z2371 110)⟩,⟨⟨Z596,(R Z3102 u122 122),Z596,Z596⟩,⟨Z1200,Z4017,Z1200,Z1200⟩,(R u36 Z1803 36),(R u57 Z2502 57)⟩,⟨⟨(R Z760 u8 8),Z3410,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨(R u26 Z1379 26),Z4114,(R u26 Z1379 26),(R u26 Z1379 26)⟩,(R u71 Z1994 71),Z2647⟩,⟨⟨Z925,Z3589,Z925,Z925⟩,Z1496,(R Z2222 u105 105),Z2755⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z2782,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z963,Z3629,Z963,Z963⟩,Z1537,Z2242⟩,⟨⟨Z506,Z2903,Z506,Z506⟩,⟨(R u70 Z1100 70),Z3805,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1679 65),Z2409⟩,⟨⟨(R u6 Z644 6),Z3302,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u121 Z1261 121),Z4040,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1879,Z2554⟩,⟨⟨(R u1 Z806 1),Z3470,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1408,Z4134,Z1408,Z1408⟩,(R (R Z2059 u72 72) u100 100),(R u36 Z2667 36)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2803,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z990,Z3680,Z990,Z990⟩,(R Z1582 u127 127),(R Z2275 u100 100)⟩,⟨⟨Z532,(R u121 Z2938 121),Z532,Z532⟩,⟨(R u71 Z1139 71),Z3831,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1725,(R (R Z2458 u46 46) u64 64)⟩,⟨⟨(R u7 Z694 7),Z3320,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1322,Z4072,Z1322,Z1322⟩,(R u6 Z1921 6),(R Z2589 u122 122)⟩,⟨⟨(R u26 Z854 26),Z3512,(R u26 Z854 26),(R u26 Z854 26)⟩,⟨Z1449,(R (R Z4152 u63 63) u127 127),Z1449,Z1449⟩,Z2126,(R Z2699 u100 100)⟩⟩,⟨⟨⟨Z421,Z2836,Z421,Z421⟩,⟨(R Z1027 u5 5),Z3722,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1617,(R u110 Z2357 110)⟩,⟨⟨Z575,Z3083,Z575,Z575⟩,⟨Z1176,Z3866,Z1176,Z1176⟩,(R Z1772 u3 3),(R u110 Z2475 110)⟩,⟨⟨(R u71 Z730 71),Z3373,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1360,(R (R Z4089 u63 63) u127 127),Z1360,Z1360⟩,(R u7 Z1967 7),Z2625⟩,⟨⟨Z900,Z3564,Z900,Z900⟩,(R Z1480 u125 125),(R Z2193 u59 59),Z2733⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),(R Z2884 u64 64),(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,⟨Z1057,Z3763,Z1057,Z1057⟩,Z1637,(R u110 Z2377 110)⟩,⟨⟨Z609,(R u57 Z3112 57),Z609,Z609⟩,⟨(R Z1210 u72 72),Z4022,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u36 Z1812 36),Z2511⟩,⟨⟨Z769,Z3422,Z769,Z769⟩,⟨Z1383,Z4118,Z1383,Z1383⟩,(R u71 Z2002 71),Z2651⟩,⟨⟨Z931,Z3598,Z931,Z931⟩,Z1509,Z2226,Z2759⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2786,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z972,Z3651,Z972,Z972⟩,Z1546,Z2253⟩,⟨⟨Z513,Z2908,Z513,Z513⟩,⟨Z1110,Z3816,Z1110,Z1110⟩,Z1693,Z2415⟩,⟨⟨(R u70 Z661 70),Z3306,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u26 Z1272 26),Z4044,(R u26 Z1272 26),(R u26 Z1272 26)⟩,Z1889,(R Z2563 u58 58)⟩,⟨⟨(R u65 Z824 65),Z3477,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1418,Z4140,Z1418,Z1418⟩,(R u57 Z2070 57),Z2678⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2807,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z998,Z3701,Z998,Z998⟩,(R Z1586 u127 127),(R Z2297 u46 46)⟩,⟨⟨Z551,(R u121 Z3028 121),Z551,Z551⟩,⟨(R u71 Z1148 71),Z3837,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1742 u66 66) u100 100),(R u110 Z2462 110)⟩,⟨⟨(R u7 Z701 7),Z3327,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1344 u59 59),(R (R Z4076 u63 63) u127 127),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1938 70),Z2594⟩,⟨⟨(R u26 Z863 26),Z3521,(R u26 Z863 26),(R u26 Z863 26)⟩,⟨Z1455,Z4156,Z1455,Z1455⟩,(R Z2141 u58 58),Z2703⟩⟩,⟨⟨⟨(R u26 Z431 26),Z2845,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨Z1034,Z3737,Z1034,Z1034⟩,Z1621,(R u110 Z2361 110)⟩,⟨⟨Z579,Z3088,Z579,Z579⟩,⟨(R Z1186 u8 8),Z3874,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1789,Z2480⟩,⟨⟨Z743,Z3380,Z743,Z743⟩,⟨Z1371,Z4095,Z1371,Z1371⟩,(R u7 Z1974 7),Z2638⟩,⟨⟨Z907,Z3570,Z907,Z907⟩,Z1484,Z2201,Z2745⟩⟩,⟨⟨⟨Z478,Z2889,Z478,Z478⟩,⟨(R u6 Z1073 6),Z3776,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1644 1),(R u110 Z2381 110)⟩,⟨⟨Z616,(R Z3129 u63 63),Z616,Z616⟩,⟨Z1216,Z4026,Z1216,Z1216⟩,(R u36 Z1823 36),(R u121 Z2523 121)⟩,⟨⟨Z777,Z3432,Z777,Z777⟩,⟨(R u26 Z1387 26),(R (R Z4122 u63 63) u127 127),(R u26 Z1387 26),(R u26 Z1387 26)⟩,Z2011,(R u36 Z2655 36)⟩,⟨⟨Z939,Z3610,Z939,Z939⟩,Z1517,Z2230,Z2764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314595 ok2314595)
