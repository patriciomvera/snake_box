import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s1862888 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 7449960551) (lf 548871) (lf 548871)) (node (lf 125905692565667) (lf 3449251) (lf 125905692565667) (lf 125905692565667)) (node (lf 1548349) (lf 138554572243056) (lf 1548349) (lf 1548349)) (lf 12617996332616565440534)) (node (node (lf 1433735) (lf 141303956299961) (lf 1433735) (lf 1433735)) (node (lf 58827831861283) (lf 12482723847) (lf 58827831861283) (lf 58827831861283)) (lf 35738356260913) (lf 995415378645057692)) (node (node (lf 100615985504407) (lf 3178773) (lf 100615985504407) (lf 100615985504407)) (node (lf 62126769446957) (lf 116558433779736) (lf 62126769446957) (lf 62126769446957)) (lf 56630687948871) (lf 1044961022799544484)) (node (node (lf 2214846491) (lf 3211591) (lf 2214846491) (lf 2214846491)) (node (lf 9076653869361651826838) (lf 12885491776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7449862223) (lf 61030076801099))) (node (node (node (lf 172037) (lf 1080995317645164718) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 3506559) (lf 56628540153895) (lf 56628540153895)) (lf 106115557187765) (lf 8120868889)) (node (node (lf 1812111379) (lf 139104127525053) (lf 1812111379) (lf 1812111379)) (node (lf 3288703019) (lf 15435874311) (lf 3288703019) (lf 3288703019)) (lf 141300197728433) (lf 14967062686)) (node (node (lf 720660063086346376) (lf 3326245) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8855301943827497287824) (lf 11274993704) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 58829979623499) (lf 131407277777095)) (node (node (lf 12819095703) (lf 3178841) (lf 12819095703) (lf 12819095703)) (node (lf 31339638497305) (lf 15435874376) (lf 31339638497305) (lf 31339638497305)) (lf 62127843418185) (lf 1071985919098699946))) (node (node (node (lf 79791760533807327459983364) (lf 132507192074417) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6715398561535624495238) (lf 12885426181) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7084401006900703232156) (lf 122610379350219)) (node (node (lf 1220629) (lf 141304157634800) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 12215001142) (lf 12684992677) (lf 12684992677)) (lf 14161584323) (lf 6913024067)) (node (node (lf 120407060603027) (lf 3211569) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550824099) (lf 12080382004) (lf 12550824099) (lf 12550824099)) (lf 1053955576194228418) (lf 62129454243913)) (node (node (lf 864779649611399312) (lf 3375461) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 106115288703129) (lf 15301640278) (lf 106115288703129) (lf 106115288703129)) (lf 6107586627) (lf 68726792429613))) (node (node (node (lf 1417349) (lf 679987) (lf 1417349) (lf 1417349)) (node (lf 101716168335525) (lf 15704342533) (lf 101716168335525) (lf 101716168335525)) (lf 4228341791) (lf 68725718605853)) (node (node (lf 117110136316053) (lf 3383707) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 15302008932) (lf 11879702695) (lf 11879702695)) (lf 117111747289283) (lf 55531981545509)) (node (node (lf 6241394717) (lf 3440955) (lf 6241394717) (lf 6241394717)) (node (lf 1499191) (lf 128655075131446) (lf 1499191) (lf 1499191)) (lf 14027432133) (lf 128108608659625)) (node (node (lf 15235113123) (lf 3285391) (lf 15235113123) (lf 15235113123)) (node (lf 11584825526706189451290) (lf 16107044960) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 51132995510293) (lf 139104396091565)))) (node (node (node (node (lf 1204357) (lf 7449927759) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 3375485) (lf 125906229469349) (lf 125906229469349)) (lf 33539064504365) (lf 5839167513)) (node (node (lf 1695919) (lf 1153058410315186360) (lf 1695919) (lf 1695919)) (node (lf 129204361732267) (lf 589831) (lf 129204361732267) (lf 129204361732267)) (lf 11806208975238779502624) (lf 6510338139)) (node (node (lf 819742003801809030) (lf 3211543) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 91882494649641645491191824) (lf 125354526933016) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 113263053914246) (lf 61029942616163)) (node (node (lf 2080595991) (lf 3162443) (lf 2080595991) (lf 2080595991)) (node (lf 31339772813353) (lf 12885688384) (lf 31339772813353) (lf 31339772813353)) (lf 14966989007) (lf 13355929156955920744490))) (node (node (node (lf 1220741) (lf 62129856946225) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 1089543) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 103916399665325) (lf 8120770585)) (node (node (lf 5570256915) (lf 139104060407996) (lf 5570256915) (lf 5570256915)) (node (lf 4094042157) (lf 16107044871) (lf 4094042157) (lf 4094042157)) (lf 9445602264933595545760) (lf 6510338129)) (node (node (lf 828750302635262088) (lf 3375401) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3557187619) (lf 126455112319016) (lf 3557187619) (lf 3557187619)) (lf 12175256455500821782594) (lf 9076870068535266394310)) (node (node (lf 1318945) (lf 3490139) (lf 1318945) (lf 1318945)) (node (lf 66524816023577) (lf 16912449608) (lf 66524816023577) (lf 66524816023577)) (lf 101553901283135817486237712) (lf 62129722712141))) (node (node (node (lf 237585) (lf 132507057856689) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 14227767301) (lf 1384489) (lf 1384489)) (lf 9298010295745849426076) (lf 999920078253867210)) (node (node (lf 29139004497941) (lf 3162371) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 12886089792) (lf 1433647) (lf 1433647)) (lf 15235342531) (lf 15504023779)) (node (node (lf 120409073901723) (lf 3424565) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661834789) (lf 131953475846196) (lf 33538661834789) (lf 33538661834789)) (lf 5436448843) (lf 57731273269289)) (node (node (lf 2886000675) (lf 3539301) (lf 2886000675) (lf 2886000675)) (node (lf 136901614280857) (lf 16643981398) (lf 136901614280857) (lf 136901614280857)) (lf 14295916739) (lf 139104396091627))) (node (node (node (lf 1679533) (lf 2023603) (lf 1679533) (lf 1679533)) (node (lf 128104984289445) (lf 16643981317) (lf 128104984289445) (lf 128104984289445)) (lf 106115691405495) (lf 68725987057741)) (node (node (lf 7822230220957683957892) (lf 3195149) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 15704662122) (lf 12819226795) (lf 12819226795)) (lf 954875284410613892) (lf 13134568224772871192612)) (node (node (lf 10805813403) (lf 3277119) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835849238) (lf 105565599039546) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15906480325) (lf 136905372803301)) (node (node (lf 29140078338083) (lf 3457393) (lf 29140078338083) (lf 29140078338083)) (node (lf 103916399648939) (lf 128658162139236) (lf 103916399648939) (lf 103916399648939)) (lf 121510330671253) (lf 9298240007368016167084)))) (node (node (node (node (lf 1335431) (lf 132507192090799) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 3473789) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738221977645) (lf 8120885321)) (node (node (lf 401425) (lf 2072701) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 704519) (lf 102816082649251) (lf 102816082649251)) (lf 106115691421857) (lf 6510338079)) (node (node (lf 13745439023113) (lf 3195163) (lf 13745439023113) (lf 13745439023113)) (node (lf 132504104607919) (lf 136349643374616) (lf 132504104607919) (lf 132504104607919)) (lf 44535120453701) (lf 56631493189671)) (node (node (lf 6375858207) (lf 3457359) (lf 6375858207) (lf 6375858207)) (node (lf 35737953558553) (lf 131954281152576) (lf 35737953558553) (lf 35737953558553)) (lf 16040714443) (lf 130307900137643))) (node (node (node (lf 188423) (lf 13577312605488510992432) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 11274616837) (lf 127004935774371) (lf 127004935774371)) (lf 139100906021021) (lf 51133398278219)) (node (node (lf 12013707411) (lf 25636356158) (lf 12013707411) (lf 12013707411)) (node (lf 7315365933) (lf 16912449543) (lf 7315365933) (lf 7315365933)) (lf 1597507) (lf 53332555735073)) (node (node (lf 50031738724379) (lf 3522857) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691405331) (lf 138549740404776) (lf 3691405331) (lf 3691405331)) (lf 120410282221763) (lf 9076870068535266164902)) (node (node (lf 53330676293657) (lf 3318163) (lf 53330676293657) (lf 53330676293657)) (node (lf 101717107974297) (lf 125358553464916) (lf 101717107974297) (lf 101717107974297)) (lf 1728595) (lf 59930565189677))) (node (node (node (lf 368669) (lf 9445818464107210014928) (lf 368669) (lf 368669)) (node (lf 31339370061863) (lf 14630469637) (lf 31339370061863) (lf 31339370061863)) (lf 4362592315) (lf 999919527894007962)) (node (node (lf 83418980732527781374738436) (lf 3227907) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 14228267092) (lf 7449485359) (lf 7449485359)) (lf 55530236715075) (lf 15772475619)) (node (node (lf 981886983818403986) (lf 3359031) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11363464594523139899412) (lf 105565330604086) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5436448837) (lf 66527500738601)) (node (node (lf 11208532131) (lf 3457383) (lf 11208532131) (lf 11208532131)) (node (lf 136901614182553) (lf 126458467762266) (lf 136901614182553) (lf 136901614182553)) (lf 1744981) (lf 130307900350669))) (node (node (node (lf 647185) (lf 135255098540210) (lf 647185) (lf 647185)) (node (lf 8560081976655523119240) (lf 1105937) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 105015911309487) (lf 105180088500219139439820828)) (node (node (lf 30238650343447) (lf 3326221) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 16644186232) (lf 16040583343) (lf 16040583343)) (lf 1026937276964839556) (lf 128108474425509)) (node (node (lf 10805813397) (lf 3440961) (lf 10805813397) (lf 10805813397)) (node (lf 135802505339063) (lf 119859250413626) (lf 135802505339063) (lf 135802505339063)) (lf 5436465227) (lf 1117024664621465828)) (node (node (lf 55528894308389) (lf 3424627) (lf 55528894308389) (lf 55528894308389)) (node (lf 105015911276699) (lf 128658296356966) (lf 105015911276699) (lf 105015911276699)) (lf 990909030104334484) (lf 62129856929895)))) (node (node (node (node (lf 1597603) (lf 131407411994799) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 3383707) (lf 30239321546787) (lf 30239321546787)) (lf 68723839311901) (lf 8120967253)) (node (node (lf 1450129) (lf 1711436585126035516) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 786439) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197744817) (lf 6376054863)) (node (node (lf 84122774184073) (lf 3277089) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607913) (lf 102265856147496) (lf 132504104607913) (lf 132504104607913)) (lf 44535120437257) (lf 13208337187768711561254)) (node (node (lf 14966595743) (lf 3227987) (lf 14966595743) (lf 14966595743)) (node (lf 66524279136281) (lf 704584) (lf 66524279136281) (lf 66524279136281)) (lf 8781650092566125297862) (lf 1071986469458690250))) (node (node (node (lf 1237127) (lf 132507192107241) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 12214255621) (lf 100617059360931) (lf 100617059360931)) (lf 139101174472877) (lf 12765570287955625000986)) (node (node (lf 14161207443) (lf 141304224751857) (lf 14161207443) (lf 14161207443)) (node (lf 15906218155) (lf 11274616849) (lf 15906218155) (lf 15906218155)) (lf 5033746499) (lf 7181475939)) (node (node (lf 10404368998033204142098) (lf 3260715) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12148170899) (lf 12080185396) (lf 12148170899) (lf 12148170899)) (lf 129206509461699) (lf 66527500755045)) (node (node (lf 106113677910169) (lf 3514795) (lf 106113677910169) (lf 106113677910169)) (node (lf 136902151184567) (lf 136353669906516) (lf 136902151184567) (lf 136902151184567)) (lf 5704933395) (lf 62129722662989))) (node (node (node (lf 1286289) (lf 9445818464106941382832) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678582308) (lf 15301640197) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 4362592303) (lf 68725987057755)) (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 14630920282) (lf 4228243495) (lf 4228243495)) (lf 55531042086981) (lf 15772442787)) (node (node (lf 4093878299) (lf 3522871) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163571348) (lf 119858981978166) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027432139) (lf 62129453998121)) (node (node (lf 11476983971) (lf 3441003) (lf 11476983971) (lf 11476983971)) (node (lf 1531963) (lf 138553095848026) (lf 1531963) (lf 1531963)) (lf 51132995624981) (lf 139104396091621))) (node (node (node (lf 9961593105864873607174) (lf 136356019617974) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 11275395112) (lf 1400875) (lf 1400875)) (lf 864796144299262110) (lf 139103053766861)) (node (node (lf 84022336846697872777953286) (lf 3260687) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695688745) (lf 100065759117336) (lf 62125695688745) (lf 62125695688745)) (lf 47834058006599) (lf 128108474179749)) (node (node (lf 14832345237) (lf 3178821) (lf 14832345237) (lf 14832345237)) (node (lf 7010591510958326464662) (lf 128655343566906) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 5302214727) (lf 1117024664621449384)) (node (node (lf 95119098552483) (lf 3252619) (lf 95119098552483) (lf 95119098552483)) (node (lf 855787295844221082) (lf 131957099724906) (lf 855787295844221082) (lf 855787295844221082)) (lf 5839052823) (lf 62129856897103))))) (node (node (node (node (node (lf 286739) (lf 61030076833839) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 3539321) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738222026805) (lf 138555109113976) (lf 35738222026805) (lf 35738222026805)) (lf 6510272597)) (node (node (lf 1695879) (lf 136905775456441) (lf 1695879) (lf 1695879)) (node (lf 10994520702001000833058) (lf 12483354682) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738356162593) (lf 1135028616763637916)) (node (node (lf 100615985488019) (lf 3195157) (lf 100615985488019) (lf 100615985488019)) (node (lf 62126769446953) (lf 10201251864) (lf 62126769446953) (lf 62126769446953)) (lf 98530627489893313900199942) (lf 1062975421309026468)) (node (node (lf 2214846487) (lf 3227975) (lf 2214846487) (lf 2214846487)) (node (lf 9076653868811560468630) (lf 116561118134336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 100949364644900102929465414) (lf 61030076801067))) (node (node (node (lf 303109) (lf 1076488969238724782) (lf 303109) (lf 303109)) (node (lf 56628540137507) (lf 3539327) (lf 56628540137507) (lf 56628540137507)) (lf 106115557187757) (lf 8120967241)) (node (node (lf 3422724115) (lf 140754468831452) (lf 3422724115) (lf 3422724115)) (node (lf 3020251173) (lf 15436144742) (lf 3020251173) (lf 3020251173)) (lf 141300197728417) (lf 14966964382)) (node (node (lf 828750302635278484) (lf 3162407) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1466419) (lf 119858042454056) (lf 1466419) (lf 1466419)) (lf 50033081278531) (lf 131407277777063)) (node (node (lf 14966579351) (lf 3277145) (lf 14966579351) (lf 14966579351)) (node (lf 66524279119913) (lf 15704342600) (lf 66524279119913) (lf 66524279119913)) (lf 62128917192781) (lf 1941613))) (node (node (node (lf 6198790635083801870468) (lf 141303419363505) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 12885991488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9298023808194401697964) (lf 122610379350171)) (node (node (lf 29138736029715) (lf 141304157634752) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 12482723857) (lf 15906218149) (lf 15906218149)) (lf 15235326147) (lf 6913024035)) (node (node (lf 120409073885339) (lf 3309873) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550824083) (lf 125356405981236) (lf 12550824083) (lf 12550824083)) (lf 1053962173398221003) (lf 62129454243881)) (node (node (lf 1335331) (lf 3391845) (lf 1335331) (lf 1335331)) (node (lf 136902151184565) (lf 15435874390) (lf 136902151184565) (lf 136902151184565)) (lf 6107586579) (lf 110016382146554406048989228))) (node (node (node (lf 1679493) (lf 203416228479026) (lf 1679493) (lf 1679493)) (node (lf 128104447402149) (lf 15704563818) (lf 128104447402149) (lf 128104447402149)) (lf 4228309039) (lf 53332555767885)) (node (node (lf 117110136348821) (lf 3178761) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 15435874321) (lf 12819243183) (lf 12819243183)) (lf 125907840311491) (lf 13134568226422340206660)) (node (node (lf 4093878293) (lf 3522875) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835947558) (lf 131953610063926) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14832771277) (lf 136905372803303)) (node (node (lf 8338730055520019054755) (lf 3375473) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105016045559987) (lf 16643981408) (lf 105016045559987) (lf 105016045559987)) (lf 12544200348022960848916) (lf 139104127590605)))) (node (node (node (node (lf 1335429) (lf 7449927727) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 3391869) (lf 125906229502117) (lf 125906229502117)) (lf 33539064504349) (lf 6510272585)) (node (node (lf 927837191354318982) (lf 140754200477880) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 1105992) (lf 102815948431523) (lf 102815948431523)) (lf 11806208975238511067168) (lf 53332690034719)) (node (node (lf 819742003734659206) (lf 3227927) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 97318524526761) (lf 126454038577176) (lf 97318524526761) (lf 97318524526761)) (lf 1035941177349128326) (lf 57731273482279)) (node (node (lf 4228112411) (lf 3195211) (lf 4228112411) (lf 4228112411)) (node (lf 31339772813337) (lf 125357211287616) (lf 31339772813337) (lf 31339772813337)) (lf 16040730831) (lf 131407546245323))) (node (node (node (lf 1351813) (lf 62129856913489) (lf 1351813) (lf 1351813)) (node (lf 88859811120685952352403462) (lf 1089553) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 103916399665309) (lf 12691900401952093700120)) (node (node (lf 82814444134824463330082835) (lf 7449862207) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315267629) (lf 16107233392) (lf 7315267629) (lf 7315267629)) (lf 9445602264933595480224) (lf 6510338081)) (node (node (lf 1269787) (lf 3408169) (lf 1269787) (lf 1269787)) (node (lf 3557187603) (lf 128654135607336) (lf 3557187603) (lf 3557187603)) (lf 12175328513094859710530) (lf 9076870068535266394278)) (node (node (lf 35736342749209) (lf 3178845) (lf 35736342749209) (lf 35736342749209)) (node (lf 94300641436780481776779288) (lf 14227783764) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 132505178595533) (lf 62129722712109))) (node (node (node (lf 368657) (lf 141303419347153) (lf 368657) (lf 368657)) (node (lf 26940786663461) (lf 14228168788) (lf 26940786663461) (lf 26940786663461)) (lf 9298023808193998979228) (lf 999920078253867162)) (node (node (lf 46732801155093) (lf 3187075) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 589841) (lf 3288719403) (lf 3288719403)) (lf 15235375299) (lf 15772459235)) (node (node (lf 120409073868947) (lf 3473717) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464596172608782372) (lf 136351522422836) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5167996997) (lf 66528037642341)) (node (node (lf 3422871587) (lf 3359079) (lf 3422871587) (lf 3422871587)) (node (lf 106115288604825) (lf 16912449622) (lf 106115288604825) (lf 106115288604825)) (lf 14295916691) (lf 132507057873101))) (node (node (node (lf 918828892453732484) (lf 1859795) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447385737) (lf 16644087928) (lf 128104447385737) (lf 128104447385737)) (lf 106115691405487) (lf 68725987057693)) (node (node (lf 1237015) (lf 3244301) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 16107044881) (lf 16040452267) (lf 16040452267)) (lf 1026932878448541828) (lf 13134568226422339960868)) (node (node (lf 10537361557) (lf 3350935) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579116744491030) (lf 12482838586) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15906611405) (lf 132506789388457)) (node (node (lf 55528894275619) (lf 3482023) (lf 55528894275619) (lf 55528894275619)) (node (lf 103916399648923) (lf 131956697071716) (lf 103916399648923) (lf 103916399648923)) (lf 120960574963908) (lf 8855504637150434525356)))) (node (node (node (node (lf 1597575) (lf 132507192058063) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 3506557) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738221977629) (lf 5839069209)) (node (node (lf 663569) (lf 208915598770268) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 1106006) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744829) (lf 6376087639)) (node (node (lf 1677910037) (lf 3244315) (lf 1677910037) (lf 1677910037)) (node (lf 106114751766697) (lf 138548666662936) (lf 106114751766697) (lf 106114751766697)) (lf 40136939708425) (lf 61029808136231)) (node (node (lf 10805829787) (lf 3178833) (lf 10805829787) (lf 10805829787)) (node (lf 66524816023607) (lf 136352327729216) (lf 66524816023607) (lf 66524816023607)) (lf 14966972615) (lf 131407411962027))) (node (node (node (lf 319495) (lf 13577312605488510795824) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 11275378728) (lf 100617059377319) (lf 100617059377319)) (lf 106115557138605) (lf 51133398278171)) (node (node (lf 14161191059) (lf 210014103650366) (lf 14161191059) (lf 14161191059)) (node (lf 11879686315) (lf 16912539772) (lf 11879686315) (lf 11879686315)) (lf 4765294659) (lf 12986944728738600452128)) (node (node (lf 50031738740763) (lf 3162411) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282405043) (lf 100067638165556) (lf 12282405043) (lf 12282405043)) (lf 129206375243971) (lf 9076870067985174806694)) (node (node (lf 87045020344130017658339344) (lf 3342687) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136901614297269) (lf 126458065109076) (lf 136901614297269) (lf 136901614297269)) (lf 5839167571) (lf 68726792478797))) (node (node (node (lf 630813) (lf 9445818464107210014896) (lf 630813) (lf 630813)) (node (lf 31339370061861) (lf 14630821978) (lf 31339370061861) (lf 31339370061861)) (lf 35738356211759) (lf 1810525)) (node (node (lf 99516071190675) (lf 3260675) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 704529) (lf 3154468903) (lf 3154468903)) (lf 55531042021443) (lf 15504007363)) (node (node (lf 1286173) (lf 3408183) (lf 1286173) (lf 1286173)) (node (lf 11363464596172608667668) (lf 12214403126) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6241787981) (lf 57731139051561)) (node (node (lf 11476967587) (lf 3539303) (lf 11476967587) (lf 11476967587)) (node (lf 7084382990303170461848) (lf 128657491050586) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 6241820755) (lf 130307900350637))) (node (node (node (lf 253959) (lf 16712130791) (lf 253959) (lf 253959)) (node (lf 8560118005452542083208) (lf 10200743943) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 105015911309471) (lf 121510733455565)) (node (node (lf 47832447000599) (lf 3162383) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651750) (lf 16912449553) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1630279) (lf 130307497681093)) (node (node (lf 12684894365) (lf 3473729) (lf 12684894365) (lf 12684894365)) (node (lf 105015642841255) (lf 12483035194) (lf 105015642841255) (lf 105015642841255)) (lf 5436465223) (lf 1080992019110461608)) (node (node (lf 55528894341157) (lf 3473779) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015911211163) (lf 131956831289446) (lf 105015911211163) (lf 105015911211163)) (lf 120960574849172) (lf 7584211051)))) (node (node (node (node (lf 873787397950718084) (lf 1080995317913796814) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 3408255) (lf 56627600613411) (lf 56627600613411)) (lf 68723570810925) (lf 6510256153)) (node (node (lf 1712273) (lf 141304224653533) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 1106016) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197744801) (lf 6376054815)) (node (node (lf 101715094462613) (lf 3178789) (lf 101715094462613) (lf 101715094462613)) (node (lf 7084346957107568115856) (lf 105564391079976) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 99135754491495030974873608) (lf 13208364209916567142438)) (node (node (lf 10671579287) (lf 3424597) (lf 10671579287) (lf 10671579287)) (node (lf 35737953542185) (lf 14630469704) (lf 35737953542185) (lf 35737953542185)) (lf 1712209) (lf 1071986469458690218))) (node (node (node (lf 1368199) (lf 141303419363565) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 12214902838) (lf 127005338427555) (lf 127005338427555)) (lf 139101174472861) (lf 12765570287955624935450)) (node (node (lf 12013756563) (lf 141304224751809) (lf 12013756563) (lf 12013756563)) (node (lf 11879686309) (lf 11275477032) (lf 11879686309) (lf 11879686309)) (lf 6644392003) (lf 6778806339)) (node (node (lf 87421711769747) (lf 3309867) (lf 87421711769747) (lf 87421711769747)) (node (lf 12550856883) (lf 116560312827956) (lf 12550856883) (lf 12550856883)) (lf 129207314800843) (lf 57731273498697)) (node (node (lf 106113677893785) (lf 3195235) (lf 106113677893785) (lf 106113677893785)) (node (lf 136901614297257) (lf 138552693194836) (lf 136901614297257) (lf 136901614297257)) (lf 6107619411) (lf 62129722662957))) (node (node (node (lf 1417361) (lf 9445818463007429755056) (lf 1417361) (lf 1417361)) (node (lf 89464347790445215167578120) (lf 15301910628) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 4362592287) (lf 53332555816989)) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 786449) (lf 7449468967) (lf 7449468967)) (lf 97926090784102505085681668) (lf 8634112179769926238370)) (node (node (lf 6241361947) (lf 3178809) (lf 6241361947) (lf 6241361947)) (node (lf 828761849185206420) (lf 12214599734) (lf 828761849185206420) (lf 828761849185206420)) (lf 13758980293) (lf 66527500509225)) (node (node (lf 12013854883) (lf 3457387) (lf 12013854883) (lf 12013854883)) (node (lf 33539064487979) (lf 15301640288) (lf 33539064487979) (lf 33539064487979)) (lf 46734814781461) (lf 132507057823949))) (node (node (node (lf 1302673) (lf 2039929) (lf 1302673) (lf 1302673)) (node (lf 32438747504683) (lf 12080701492) (lf 32438747504683) (lf 32438747504683)) (lf 864796144030826654) (lf 139103053766813)) (node (node (lf 84023517438318590189256710) (lf 3293455) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446959) (lf 102264782405656) (lf 62126769446959) (lf 62126769446959)) (lf 56630151028807) (lf 130307497435301)) (node (node (lf 14832607389) (lf 3195205) (lf 14832607389) (lf 14832607389)) (node (lf 9076653869361651925158) (lf 131953878499386) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449731147) (lf 1925227)) (node (node (lf 99517145063587) (lf 3375481) (lf 99517145063587) (lf 99517145063587)) (node (lf 855787295844155546) (lf 136355146301546) (lf 855787295844155546) (lf 855787295844155546)) (lf 52232641470535) (lf 62129856897071))))) (node (node (node (node (node (lf 548883) (lf 7449960527) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 3187075) (lf 99517413531813) (lf 99517413531813)) (lf 35738222026781) (lf 5839167561)) (node (node (lf 1433759) (lf 141303956185273) (lf 1433759) (lf 1433759)) (node (lf 10994736874783114616866) (lf 12885426183) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208975238779568176) (lf 1135028616360984732)) (node (node (lf 711652314142883974) (lf 3227925) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 91880723694654925561987088) (lf 119856968712216) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 98531217785703672605851654) (lf 1062977070777794724)) (node (node (lf 4228128799) (lf 3342663) (lf 4228128799) (lf 4228128799)) (node (lf 1515577) (lf 12885606464) (lf 1515577) (lf 1515577)) (lf 14027448523) (lf 13355938164705535475786))) (node (node (node (lf 565253) (lf 1974385) (lf 565253) (lf 565253)) (node (lf 56628540203047) (lf 57349) (lf 56628540203047) (lf 56628540203047)) (lf 106115557187741) (lf 6510157849)) (node (node (lf 5570207763) (lf 140754468831420) (lf 5570207763) (lf 5570207763)) (node (lf 7315234859) (lf 15704342535) (lf 7315234859) (lf 7315234859)) (lf 7121298999747529801888) (lf 6510338141)) (node (node (lf 828746454143238280) (lf 3211559) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3691421747) (lf 11275075624) (lf 3691421747) (lf 3691421747)) (lf 58829979639883) (lf 135805324288167)) (node (node (lf 14966841503) (lf 3359067) (lf 14966841503) (lf 14966841503)) (node (lf 35737953443865) (lf 16107044936) (lf 35737953443865) (lf 35737953443865)) (lf 62128917192777) (lf 62129722712165))) (node (node (node (lf 684626317392527492) (lf 141303419347177) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8486322024707362447494) (lf 589829) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9298023808194401697948) (lf 121510733373595)) (node (node (lf 29139004465171) (lf 141304157569216) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906349229) (lf 12483436602) (lf 15906349229) (lf 15906349229)) (lf 13624729795) (lf 7181459523)) (node (node (lf 102815008776339) (lf 3375413) (lf 102815008776339) (lf 102815008776339)) (node (lf 6863008549520194945170) (lf 126455917625396) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1053962173263995074) (lf 66527500755017)) (node (node (lf 2617548835) (lf 3424613) (lf 2617548835) (lf 2617548835)) (node (lf 101716973658265) (lf 15704342614) (lf 101716973658265) (lf 101716973658265)) (lf 102157552558725185994768402) (lf 110016824868412175078228012))) (node (node (node (lf 1417373) (lf 2023651) (lf 1417373) (lf 1417373)) (node (lf 101716705222823) (lf 16107044869) (lf 101716705222823) (lf 101716705222823)) (lf 4228309023) (lf 68725987057749)) (node (node (lf 6641530511650192507012) (lf 3227913) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 15436226662) (lf 16040468655) (lf 16040468655)) (lf 125908377182403) (lf 13134568226422340206628)) (node (node (lf 6241361941) (lf 3178813) (lf 6241361941) (lf 6241361941)) (node (lf 11437260579666835947542) (lf 136351656640566) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 15906513101) (lf 132506789404841)) (node (node (lf 1351717) (lf 3408241) (lf 1351717) (lf 1351717)) (node (lf 105016045559979) (lf 16912449632) (lf 105016045559979) (lf 105016045559979)) (lf 121510330785989) (lf 139104127590573)))) (node (node (node (node (lf 1597573) (lf 132507192090855) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 3416479) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570860085) (lf 8120967255)) (node (node (lf 139273) (lf 136905708339384) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 14227767303) (lf 129204227498147) (lf 129204227498147)) (lf 11806208974138999439392) (lf 6510338135)) (node (node (lf 1253401) (lf 3277079) (lf 1253401) (lf 1253401)) (node (lf 106114751783085) (lf 128653061865496) (lf 106114751783085) (lf 106114751783085)) (lf 126457193447558) (lf 61029808365639)) (node (node (lf 6375596059) (lf 3293515) (lf 6375596059) (lf 6375596059)) (node (lf 66524279136309) (lf 126456722931776) (lf 66524279136309) (lf 66524279136309)) (lf 13893198023) (lf 131407546245291))) (node (node (node (lf 1613957) (lf 62129722695729) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 10200743941) (lf 96218610196643) (lf 96218610196643)) (lf 139100906021045) (lf 1794139)) (node (node (lf 10134659219) (lf 25636487262) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 16643981319) (lf 4094009381) (lf 4094009381)) (lf 9445602264933327044768) (lf 6510321745)) (node (node (lf 32437673631771) (lf 3424553) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959873587) (lf 131952670539816) (lf 3959873587) (lf 3959873587)) (lf 120410416455883) (lf 8781695141208057757862)) (node (node (lf 53330676293663) (lf 3277149) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288719541) (lf 119860995244116) (lf 106115288719541) (lf 106115288719541)) (lf 114912791199888) (lf 68726792478821))) (node (node (node (lf 630801) (lf 141303419314353) (lf 630801) (lf 630801)) (node (lf 31338833174565) (lf 704517) (lf 31338833174565) (lf 31338833174565)) (lf 1564735) (lf 999920078253801626)) (node (node (lf 46732801187861) (lf 3195139) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 1187912) (lf 3288719399) (lf 3288719399)) (lf 8338874188302428700867) (lf 15369789635)) (node (node (lf 837756402579759250) (lf 3506485) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608782356) (lf 138550545711156) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6241755211) (lf 62129454227529)) (node (node (lf 6644097059) (lf 3408231) (lf 6644097059) (lf 6644097059)) (node (lf 136902151184553) (lf 14630518874) (lf 136902151184553) (lf 136902151184553)) (lf 14698569923) (lf 132507057873069))) (node (node (node (lf 253969) (lf 1859763) (lf 253969) (lf 253969)) (node (lf 6789194545579406164104) (lf 16912523388) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691405471) (lf 68725718556749)) (node (node (lf 30238247673875) (lf 3260685) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226791) (lf 16107315312) (lf 12819226791) (lf 12819226791)) (lf 1026937276495052932) (lf 130307766132963)) (node (node (lf 12684861595) (lf 3375425) (lf 12684861595) (lf 12684861595)) (node (lf 105015777091751) (lf 116560715481146) (lf 105015777091751) (lf 105015777091751)) (lf 8707854109071898132676) (lf 136904835899561)) (node (node (lf 29140078370853) (lf 3359091) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916399583387) (lf 136354743648356) (lf 103916399583387) (lf 103916399583387)) (lf 120960574963860) (lf 9298240007367613317292)))) (node (node (node (node (lf 1335443) (lf 132507192058031) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 3539325) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 68723839311925) (lf 8120885273)) (node (node (lf 1187977) (lf 208915598770236) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 14630469639) (lf 129205167055019) (lf 129205167055019)) (lf 106115691389105) (lf 6376087631)) (node (node (lf 2214797335) (lf 3277083) (lf 2214797335) (lf 2214797335)) (node (lf 132503030833321) (lf 98967321215016) (lf 132503030833321) (lf 132503030833321)) (lf 5436416071) (lf 13208364209916567371846)) (node (node (lf 10805829783) (lf 3211601) (lf 10805829783) (lf 10805829783)) (node (lf 31339772715033) (lf 138551351017536) (lf 31339772715033) (lf 31339772715033)) (lf 16040714439) (lf 131407411765419))) (node (node (node (lf 581639) (lf 13577312605488242360368) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 12080021509) (lf 127005338443943) (lf 127005338443943)) (lf 106115557138589) (lf 51133398212635)) (node (node (lf 10403111059) (lf 210014103650366) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 10200743953) (lf 11611234469) (lf 11611234469)) (lf 5033730115) (lf 1859683)) (node (node (lf 50031738707987) (lf 3195179) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550840499) (lf 102266661453876) (lf 12550840499) (lf 12550840499)) (lf 129207314784459) (lf 1908841)) (node (node (lf 87046200935750735069642768) (lf 3375457) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115288719529) (lf 128657088397396) (lf 106115288719529) (lf 106115288719529)) (lf 6107603027) (lf 68726792478765))) (node (node (node (lf 630829) (lf 8892402629997261095088) (lf 630829) (lf 630829)) (node (lf 57727649128485) (lf 786437) (lf 57727649128485) (lf 57727649128485)) (lf 35738356211743) (lf 53332555817045)) (node (node (lf 117108257235091) (lf 3326211) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 1187926) (lf 4228243499) (lf 4228243499)) (lf 55530505183301) (lf 15504007331)) (node (node (lf 2214830107) (lf 3424567) (lf 2214830107) (lf 2214830107)) (node (lf 103915996881045) (lf 116560447045686) (lf 103915996881045) (lf 103915996881045)) (lf 6241755205) (lf 66528037642313)) (node (node (lf 12013838499) (lf 3359083) (lf 12013838499) (lf 12013838499)) (node (lf 9150449853405433594024) (lf 131956025983066) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 5704933445) (lf 139104127639757))) (node (node (node (lf 385055) (lf 16712130743) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 10201653272) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 864796144299327662) (lf 139103053766869)) (node (node (lf 47832446984211) (lf 3211535) (lf 47832446984211) (lf 47832446984211)) (node (lf 1450033) (lf 92369177608216) (lf 1450033) (lf 1450033)) (lf 43435608825923) (lf 130307766132933)) (node (node (lf 14832378013) (lf 3522881) (lf 14832378013) (lf 14832378013)) (node (lf 105015642742935) (lf 125356808634426) (lf 105015642742935) (lf 105015642742935)) (lf 6376005711) (lf 1117020816129425576)) (node (node (lf 88253503491431971867082756) (lf 3506547) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 102816351084699) (lf 136354877866086) (lf 102816351084699) (lf 102816351084699)) (lf 5839151127) (lf 62129856929839)))) (node (node (node (node (lf 1089541) (lf 1080995317913796782) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 3441023) (lf 30239724216359) (lf 30239724216359)) (lf 68723570810909) (lf 8120868937)) (node (node (lf 1204243) (lf 141304224653501) (lf 1204243) (lf 1204243)) (node (lf 1053944579064430763) (lf 15301640199) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115557171377) (lf 105784551419033653416149022)) (node (node (lf 101715094446217) (lf 3227941) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855234388183685070992) (lf 11274879016) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1663051) (lf 13208364209366475784230)) (node (node (lf 12819095707) (lf 3408215) (lf 12819095707) (lf 12819095707)) (node (lf 35737953542169) (lf 786504) (lf 35737953542169) (lf 35737953542169)) (lf 62127843434569) (lf 1071986469458493610))) (node (node (node (lf 1630343) (lf 132507192107185) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 12482723845) (lf 127005875298467) (lf 127005875298467)) (lf 139100905971885) (lf 12765570287405265141786)) (node (node (lf 14161240211) (lf 141304224686273) (lf 14161240211) (lf 14161240211)) (node (lf 12685025453) (lf 12080783412) (lf 12685025453) (lf 12685025453)) (lf 13356277955) (lf 6778806307)) (node (node (lf 120407194837147) (lf 3326251) (lf 120407194837147) (lf 120407194837147)) (node (lf 12282388643) (lf 12080300084) (lf 12282388643) (lf 12282388643)) (lf 129207314768067) (lf 57731273498665)) (node (node (lf 725166411895472272) (lf 3228003) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 136901614297241) (lf 14630469718) (lf 136901614297241) (lf 136901614297241)) (lf 5839151171) (lf 68727060930637))) (node (node (node (lf 1679505) (lf 811091) (lf 1679505) (lf 1679505)) (node (lf 89464347826474012186542088) (lf 15435874309) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 4228341815) (lf 68725718605909)) (node (node (lf 99516339658901) (lf 3482023) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 1187936) (lf 7449600047) (lf 7449600047)) (lf 97926681079912863791333380) (lf 1876069)) (node (node (lf 2214830101) (lf 3359035) (lf 2214830101) (lf 2214830101)) (node (lf 846776247694688404) (lf 125356540198966) (lf 846776247694688404) (lf 846776247694688404)) (lf 14832738507) (lf 132506789404901)) (node (node (lf 15235080355) (lf 3309933) (lf 15235080355) (lf 15235080355)) (node (lf 11584834534455804051498) (lf 15435874400) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6241820741) (lf 132507057823917))) (node (node (node (lf 1695889) (lf 206716307046456) (lf 1695889) (lf 1695889)) (node (lf 32438613270563) (lf 12214255623) (lf 32438613270563) (lf 32438613270563)) (lf 860289795624386718) (lf 139103053717709)) (node (node (lf 87421443301523) (lf 3326223) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416605737) (lf 105563317338136) (lf 35737416605737) (lf 35737416605737)) (lf 56630687899719) (lf 1062977070778040516)) (node (node (lf 8117414157133615939732) (lf 3227973) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9076653869361651925142) (lf 136351925076026) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6375989319) (lf 61030211084331)) (node (node (lf 125905424130211) (lf 3408249) (lf 125905424130211) (lf 125905424130211)) (node (lf 846779546229620890) (lf 138554169589866) (lf 846779546229620890) (lf 846779546229620890)) (lf 52232641470487) (lf 7584211023))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 7449960495) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692598437) (lf 3219847) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311931) (lf 8120885333)) (node (node (lf 1695903) (lf 140754200477928) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 12886007872) (lf 102816082665643) (lf 102816082665643)) (lf 11806208975238779568160) (lf 1826911)) (node (node (lf 819738705199775878) (lf 3277077) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 91882494582086001678942224) (lf 10201333784) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 127007486173379) (lf 1892455)) (node (node (lf 6375612447) (lf 3424585) (lf 6375612447) (lf 6375612447)) (node (lf 35737953558581) (lf 119859653066816) (lf 35737953558581) (lf 35737953558581)) (lf 14027448519) (lf 13355938164705535475754))) (node (node (node (lf 1122437) (lf 62129856946257) (lf 1122437) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 1105925) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139101174472891) (lf 8120967193)) (node (node (lf 1812127763) (lf 140754468700348) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 15704580202) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545776) (lf 53332690051153)) (node (node (lf 828750302635278472) (lf 3227943) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3959857203) (lf 125355600674856) (lf 3959857203) (lf 3959857203)) (lf 58829979607107) (lf 128108608413863)) (node (node (lf 8191210140627843104918) (lf 3391835) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524816023593) (lf 16643981384) (lf 66524816023593) (lf 66524816023593)) (lf 101553310987325458780586000) (lf 68727060930667))) (node (node (node (lf 756683911430455428) (lf 132507057856721) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8486322024707295297670) (lf 1089608) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9298023808194401632412) (lf 122610245001371)) (node (node (lf 46732801122323) (lf 141303889133760) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709976289488486564) (lf 12885426193) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14161600707) (lf 106993846205060452603936802)) (node (node (lf 120407194820755) (lf 3391797) (lf 120407194820755) (lf 120407194820755)) (node (lf 1482805) (lf 128654940913716) (lf 1482805) (lf 1482805)) (lf 1679437) (lf 66527500754985)) (node (node (lf 2885984291) (lf 3457381) (lf 2885984291) (lf 2885984291)) (node (lf 136901614280873) (lf 16107044950) (lf 136901614280873) (lf 136901614280873)) (lf 14698586323) (lf 132507057873125))) (node (node (node (lf 1679517) (lf 2023635) (lf 1679517) (lf 1679517)) (node (lf 101716705222821) (lf 16107217008) (lf 101716705222821) (lf 101716705222821)) (lf 96111964126363120197550110) (lf 53332555767837)) (node (node (lf 7822122132367603810436) (lf 3178765) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 15704342545) (lf 11745452199) (lf 11745452199)) (lf 125908377247941) (lf 13134550210374361710628)) (node (node (lf 6241624093) (lf 3309885) (lf 6241624093) (lf 6241624093)) (node (lf 11437233557518980268054) (lf 138550679928886) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14832738501) (lf 136904835915945)) (node (node (lf 29139809902627) (lf 3441009) (lf 29139809902627) (lf 29139809902627)) (node (lf 105016045559963) (lf 126459138850916) (lf 105016045559963) (lf 105016045559963)) (lf 121510330785941) (lf 9298240007368016167116)))) (node (node (node (node (lf 1204359) (lf 132507192090831) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 3441021) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570860077) (lf 6510272537)) (node (node (lf 270353) (lf 140754200363192) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 14228185172) (lf 129205167038635) (lf 129205167038635)) (lf 106115691421881) (lf 6510338127)) (node (node (lf 18143619768341) (lf 3162395) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849705) (lf 131951596797976) (lf 132503030849705) (lf 132503030849705)) (lf 126457663250566) (lf 61029808365607)) (node (node (lf 4228112407) (lf 3342667) (lf 4228112407) (lf 4228112407)) (node (lf 35737953558569) (lf 128655746220096) (lf 35737953558569) (lf 35737953558569)) (lf 14966972619) (lf 130307900334251))) (node (node (node (lf 73735) (lf 13577312605488510992464) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 10201636888) (lf 100616656707747) (lf 100616656707747)) (lf 139100906021037) (lf 52233044189211)) (node (node (lf 10403094675) (lf 25636487230) (lf 10403094675) (lf 10403094675)) (node (lf 7315234853) (lf 16644104312) (lf 7315234853) (lf 7315234853)) (lf 9445602263833815416992) (lf 6510321697)) (node (node (lf 50029725442067) (lf 3457321) (lf 50029725442067) (lf 50029725442067)) (node (lf 3691405347) (lf 136350717116456) (lf 3691405347) (lf 3691405347)) (lf 129206509478091) (lf 9076843046387410583718)) (node (node (lf 53330676293661) (lf 3342685) (lf 53330676293661) (lf 53330676293661)) (node (lf 101717107974313) (lf 14227865684) (lf 101717107974313) (lf 101717107974313)) (lf 131955422757008) (lf 59930565189709))) (node (node (node (lf 237573) (lf 132506789224625) (lf 237573) (lf 237573)) (node (lf 57727112241189) (lf 1089622) (lf 57727112241189) (lf 57727112241189)) (lf 35738356244535) (lf 990912328639266970)) (node (node (lf 83417800140907063963435012) (lf 3219847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 14227767313) (lf 4228259887) (lf 4228259887)) (lf 1613893) (lf 15369789603)) (node (node (lf 981871590655615122) (lf 3522869) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363446580124630417428) (lf 102266795671606) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315497035) (lf 62129454227497)) (node (node (lf 6644129827) (lf 3424615) (lf 6644129827) (lf 6644129827)) (node (lf 136902151184537) (lf 125358956118106) (lf 136902151184537) (lf 136902151184537)) (lf 14698569875) (lf 139104127639781))) (node (node (node (lf 385041) (lf 1728691) (lf 385041) (lf 385041)) (node (lf 8560118009301034123428) (lf 139271) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691372703) (lf 68725718556701)) (node (node (lf 47830433718291) (lf 3293453) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452263) (lf 16643981329) (lf 16040452263) (lf 16040452263)) (lf 8412670172895966150788) (lf 128108474425541)) (node (node (lf 14832345243) (lf 3408193) (lf 14832345243) (lf 14832345243)) (node (lf 105015777091735) (lf 12482953274) (lf 105015777091735) (lf 105015777091735)) (lf 1695823) (lf 136905372803241)) (node (node (lf 55528357437477) (lf 3391859) (lf 55528357437477) (lf 55528357437477)) (node (lf 105015911276715) (lf 138553766936676) (lf 105015911276715) (lf 105015911276715)) (lf 117112082825364) (lf 1957999)))) (node (node (node (node (lf 1597587) (lf 131407411994831) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 3359103) (lf 1368103) (lf 1368103)) (lf 68723839311917) (lf 6510256201)) (node (node (lf 1319057) (lf 208915598639164) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 14630838362) (lf 129205167022243) (lf 129205167022243)) (lf 141300197744825) (lf 6376087583)) (node (node (lf 2214797333) (lf 3178785) (lf 2214797333) (lf 2214797333)) (node (lf 132504104607917) (lf 100066832859176) (lf 132504104607917) (lf 132504104607917)) (lf 5436416069) (lf 13208364209916567371814)) (node (node (lf 12819112095) (lf 3342673) (lf 12819112095) (lf 12819112095)) (node (lf 66524279136297) (lf 14227767368) (lf 66524279136297) (lf 66524279136297)) (lf 16040845519) (lf 129207851638955))) (node (node (node (lf 1122439) (lf 13577312604388730732592) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 12080685108) (lf 127005875314855) (lf 127005875314855)) (lf 139101174472885) (lf 12765570287955625001034)) (node (node (lf 12013723795) (lf 210014103650366) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 10201735192) (lf 12684992683) (lf 12684992683)) (lf 6644342851) (lf 6913040483)) (node (node (lf 10404224882845128286226) (lf 3244331) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12148170915) (lf 105565196386356) (lf 12148170915) (lf 12148170915)) (lf 120410416439491) (lf 62129454243941)) (node (node (lf 88521357631641) (lf 3490145) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115288719513) (lf 131955623329876) (lf 106115288719513) (lf 106115288719513)) (lf 5704933443) (lf 68727060930661))) (node (node (node (lf 9887797121271134814212) (lf 9445818464107209818288) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57728185999397) (lf 1089632) (lf 57728185999397) (lf 57728185999397)) (lf 4362592311) (lf 53332555817037)) (node (node (lf 99516339626131) (lf 3350935) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 14630469649) (lf 7449468971) (lf 7449468971)) (lf 55531042054213) (lf 15772442819)) (node (node (lf 1946378261) (lf 3473719) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163571364) (lf 12214517814) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315628109) (lf 66528037642281)) (node (node (lf 15235063971) (lf 3391851) (lf 15235063971) (lf 15235063971)) (node (lf 9150449853405433594008) (lf 136354072559706) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 5704933397) (lf 139104127639725))) (node (node (node (lf 647215) (lf 16577781943) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 11274616839) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 864796144299327646) (lf 121510733455517)) (node (node (lf 47832447049751) (lf 3244303) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737416622121) (lf 98966247473176) (lf 35737416622121) (lf 35737416622121)) (lf 56629748359235) (lf 130307766132901)) (node (node (lf 12684861589) (lf 3547567) (lf 12684861589) (lf 12684861589)) (node (lf 135802505322663) (lf 126456320278586) (lf 135802505322663) (lf 135802505322663)) (lf 7449747535) (lf 1117024664621465768)) (node (node (lf 88255274378863047984037892) (lf 3539315) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 855787295844221098) (lf 138553901154406) (lf 855787295844221098) (lf 855787295844221098)) (lf 6376054855) (lf 7584211047)))) (node (node (node (node (lf 73733) (lf 1080995317913600174) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 3473791) (lf 56628003282983) (lf 56628003282983)) (lf 95509714830349899919622172) (lf 5704851481)) (node (node (lf 1543675923) (lf 141304224522429) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064422562) (lf 15301927012) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115557171361) (lf 14967062734)) (node (node (lf 6789122479188201341064) (lf 3309861) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827497320592) (lf 116559507521576) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829040083011) (lf 135805726957799)) (node (node (lf 14966579355) (lf 3424599) (lf 14966579355) (lf 14966579355)) (node (lf 66524816023605) (lf 15301640264) (lf 66524816023605) (lf 66524816023605)) (lf 62128917192783) (lf 1062978719843958954))) (node (node (node (lf 40134926082057) (lf 141303419363561) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 12483338298) (lf 127005875364007) (lf 127005875364007)) (lf 139100905971869) (lf 122610379350227)) (node (node (lf 7748434236364146507923) (lf 141303956250817) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906250925) (lf 12214255633) (lf 15906250925) (lf 15906250925)) (lf 13624713411) (lf 7181492323)) (node (node (lf 102814874558611) (lf 3178801) (lf 102814874558611) (lf 102814874558611)) (node (lf 12282388627) (lf 119858847760436) (lf 12282388627) (lf 12282388627)) (lf 981897982156300482) (lf 66528037642343)) (node (node (lf 864779649745649808) (lf 3260771) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115288703145) (lf 786518) (lf 106115288703145) (lf 106115288703145)) (lf 5839151123) (lf 68727060930605))) (node (node (node (lf 1286277) (lf 811059) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678565896) (lf 15436128358) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 4228341807) (lf 68725718605901)) (node (node (lf 117108525703317) (lf 3547567) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 15301640209) (lf 11879702699) (lf 11879702699)) (lf 97926681115943859833552900) (lf 59930162520101)) (node (node (lf 4093911069) (lf 3391803) (lf 4093911069) (lf 4093911069)) (node (lf 846777897163456660) (lf 126456051843126) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480331) (lf 136904835916005)) (node (node (lf 12013887651) (lf 3342701) (lf 12013887651) (lf 12013887651)) (node (lf 11584834534455804051482) (lf 15704342624) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 5704818709) (lf 139104396091597))) (node (node (node (lf 1302663) (lf 141303956300009) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 12214919222) (lf 58827831877675) (lf 58827831877675)) (lf 1581121) (lf 139103053717661)) (node (node (lf 100615582834835) (lf 3490067) (lf 100615582834835) (lf 100615582834835)) (node (lf 62125695672361) (lf 10201137176) (lf 62125695672361) (lf 62125695672361)) (lf 56630687883331) (lf 1062977070778040484)) (node (node (lf 1302559) (lf 3342661) (lf 1302559) (lf 1302559)) (node (lf 9076626847213796245654) (lf 138550948364346) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7449731143) (lf 59930565173291)) (node (node (lf 99517413499043) (lf 3424633) (lf 99517413499043) (lf 99517413499043)) (node (lf 855786745484361882) (lf 136355548954736) (lf 855786745484361882) (lf 855786745484361882)) (lf 47834326425623) (lf 7584210991))))))
set_option maxRecDepth 524288 in
private def p1862888 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34ce35c87a50fe634cc3724dbd87722b026ddc3bb06fd36e620088a89b6f0f1c4444db598da1b926d9c23d0e6536c62a0865099b7114466d49759446121c46fc8df12e9331627e8cc49b5f1fcc6d6c68d115930c66188d949b57115c1b14da9849620c2618cc311389369e1d9833306ad36962d2882e9b47169441b4ac5889a11742558427158936861b1824b0909367e2de88ca9b3b03cc6cdc44f06c936663d188a89b2f06c422884869b2b1eb444a4d9386c633fc4aa4d918d721e943a586e29b1f001c49288cd940e23326c6c5a50fe620ba629cc5300f1310e27e85a5105e278c50c8c429b170c941b24d89835a11542454d8781920d326c2c80115d1360e4008716989b100c24348e791ce015a465c8cb1899360620a88969aff032c1a6427f84fe0a0431c8637026204d42938521189135f666486e4916711444594989940a2622222c4bf0ab613ba221c44500ca110a6bdc5c70c95338e45e8d79199e1f7c6714d79914e229433f8d009aef08dc13a4ccf8876333a6bac5650ac21bf26b9c81504761caa6b8c56709d135766ae8d71163a1d3c5cf4d718eb21d345934d6f902a21626b6cbc10e6e2f0a6aecd5d17d5358e6af87e30fca358a6b5cd690e6a359404c809b159a216c3a987d915c135a639a802b005a291c3a4875314be296c6b3c6c90e0135966af87e10fbe358e62c806b1ac310ec4534d5f9146229421c8c589abb2e943a98b2c9ab7356c5d087531651356e39d873d1639316633d8c589a7b1fbc456494f929e34f443e4d359a6a27ea6acc4bd0bd523864708a171a89355e22e8d129aab0b040354d5388ae22ba6a8c6d10e51353e4498d4d998228226a5c6fd113617aa6a4c68d1a89351e50c89c09a8b115c458499f9402267a6a1ca4d14aa182c5224969992a2702233c07908ce23e44f089689a8313f438a4d3f8d9621c2682c5751a090c661df83189a7b237c5014d3b866a10841ab48fd9366235e03c88d711f934e643a888a9a6f10341ef4d3591c2285c6894d339a4a22b2698c86d0f3534be1d9888c9a2334445264d2d82960ffa695c7db00d524c646f89309a532024456492d940224b2693c8b11a4b33044e04d239a36225a690ca1711c227043734d1f8d1e22d268ec7a3112932ee0128023197534063ef8d009a3730c44a44d198fee1adc38a4d178d6e1fdc39b871699e711a46794d15846e1caa689c68d116134463098a449a1f22b466089b49a1b0bb40454d0b8ec6221a684c3b31115341e2f18a489a0b15dc456496592ca107a681c3c31115251e5068946985730ac45649c3941a270a680c7e100d524a6622892899ff32a4457471d90021c7267ec951143225b24ffc8db13fd30ae6618c2a921f28144874cfb916216044574cf980f204e447a8911940e244267bcc9f128933d621b83ad095133ce19d837c99e3139c0354cef90ea0ccc1d9837c925f101c44b48dd91ba24ba676c863128a28644f64ceb8fca01aa674c76719cf0f344444ce591c2285c4564ce38cfa228a670ca0d1415337e1e1888899bb31144a248d991b2273266dc6891161336619983ad06f90c6618c84ae99af1fbc3954cd58a7a1942669c34f19a3237c4a74ccf887201aa666c8bb1115332e1e3888c9993271c4a54cc78d7e33164008714998727ec660ca19142d32fe32c8896997b13ec38a4cbb8d6e1b9a65cc4510909249e4fc8926996f22ec65ac3b9111132ce1ee895d91c22572658c02300420d3a657c3b9111532b63af888699571f3c4524ca994022872653c3c3117e22224c1c9f91305329635f88629947327c4fd4ca191c2285c4574c6b98d6251a64fc8e1142e22c264ec33310ea0ecc1bf4c9b922a24e64f0893899330c9c206834a992f0c941c48221069e1c644a28c959432272a649c6b70dc932460bd86830aba15ac3cf4c8f886601aa639c55d18e5043e1928a17143a238446d894512da25541a68487021e0d92646c2cb0505322e4c48a0512f1322638086ff0ad21f740354c878e021bfc2b484e898f3165463c4c85852e1e82641c6b90f4a1e1a640c2310ece1cba63fc87310e131f635c87ad0f0931ee50489d59432275263cc2f1011531de3f88bdc98eb28644944c738abe228a638c86f07d6192a637c6cf10e131b64e18c6b941a27f2634c95713a327ac4e84c678446089461acc35000d31960bd83f898c70fe40d2864a98c3052c32549c791ba271a62fc0f306c93176110836298b71c0c37e876d0419311e00381f3188d316633c806a98af10c46204c558f361e84162855f00d5314e47a8c5180ae233e46788e8989f1fc438b4c4d9192001a625c6d70a7a1e7a624c007188f015c4648a0511cd311650c89509887272c38a4c418fae1f540354c3f866a10841fc4c3d88ba22ba61dc7b71873105444a4c378a6e133261ac079119a281c47a4c3391ea01e2618c8db141d30be26184bf0f3130b6118872e98571cfc43e4c298e9621f2613c4e50bdd30960fd835a984703842f74c21873e2d4260fcc1b177e30763118b98983718343088b9c98332d4c3088b56982f30545a8839f166530561c68393166d304e6098bed17ea1cdc5ff4c1398262f9c39f8bea98271ce43a58bf298232f043068bda980f301c607cc0b181b2eac3068bae98171864604c607177d301e5dc8bc90c062f8a602c029015e05ac0a6807b00d5) (ReplayFast.packedGroup 6 0x35ce43b8e869ae30edc7354d478e7a351a640c6d51ae503ee01880fa86130244184430781220c1a0d9c08f036506d604781b481a30084068430581220c120fac02303e907de01181f6845300cc11442278066089a115c0330455140e01a85028a0b00d428244dd804a137226dc02509b5137e01284de8b4f024c2d345af8daa3202020c01f008116a604985a8819f008406745ad91763ad22b2c3c31a75026e04d85648a1f00b46b84509807a1422286c03d0a19142e01e850e89db00f42854047805a13b201bc037008d0c8604d85ae863b026c2d640e580520392073c02901cd03a601480e88133026418e431b81320c6a0e0c0990641010e01b8042812f025c0e04045806e0112646c2a1191906f604b81bc98f300f463c410580720412084c0390211041e01c8106848b00ec122424180760902085c039021513a601684e8863f026418f4215805608520dfc097037d091e01d8246848700ec12144ef805a13ba275c02d09d513c601684f0842700ac109420f8056083a108c02b04210836015820c9d33025c74c4eb380523aca729c55b1ca51116016844491931adc36086c3000e07dc4648a0512353bee19d8e869df306c41ce84869def05ec3428ef580d2112a779c53b0c913bc629d879e9ddf22fc776c76f111d3bae5d78ee997563b9e3058b96994b285c45749ef941a27bc652458b90a6162c42d45118a2220ba772c76711193b8e3b6888c9dc30e2c62f49db93d6276a76fc20704ed3b764fd8cc11b7d3b6e3c8864e9d930d2c4a4ca011291275e50689d699d305a425448f590e633a2474cecb100a01e447a8a0711d23b243da87b300ad3b66439888c9daf067c1fc4ed58f961f340354ed398822292768c28f07ed3b3e5dc8623172d23ce47980789d9b0ae414d4de789fa379a765c66b083a225a764c8951126107420d866900ad3b1e16e82db06c53b16232869111613b0e064841d069923be02b89b111dd3b063d388949d7f19645d64df78b4a37dc6d64e8f9d1e20ba75ecdbf1a9a383275dc6b71761233646680069d730c14467c057119e2502698cd3107ed25f64fc897c9d6f1fdc6d6497b940e25ea75ac42711493ace057816b01d13ac60ed81d907ed3abe69e872a9d5b285c4184eab8cb2224a754cd4d11293a9e15a83f69d4b088c36187169d471a24750c80111593a7e14b83f69d3b10842544e9b871a2cea74cc19302d206f274bc76f11113a563b688889beb20bc4e5cdf513953a4e2dd8bac9d2320c4747c8951d1b33844f24e8b87fe0fdc0b68c549a571f3c3cd47e98fba34aa3f3c7e700d21fa2744c6e50dd61aec26d4e87846e0dea4e7ca01139e1c5a742c74f1b893a0e196845d07bd3a0661e88af1cff11445a84e7d847a0e0a73dc06700ca1faa23bc5c70cea229c6bd84758c920b140b68c7300d50e0623b808508e90de61c0886906f1345643b8d149cf31c6c67fccff139d32e65928be116e60c0c65c4dc7867621c41fb83fd08e6371a73bc5090b0e165442a4e7598d60d2a739c67f0cfa01aa738c06700d21102737c5a50fe21d043d3882e9cdb0d6c1ab817701cd39ae237810106f939a65bc8407171d321e643802d0e0115962b285ac9ccf0e3c196844f06c539963b78db69cc727bc4314d0d80763432730c029005a17ba72fcb6d16d6185c5b94e5d8ed21c1272dc327064a2d3a664c1f11992351a72cc017003236f272bc6b70d722fc272ac16d0c9d23ce50288f2999333241a54e53897e15024b4c71512d21b8a728c02902ee3402727c029005a17c207cc07901f223e44f0890c9c9b0c9c1a54e4b939e280450e8dac9c931eb44494e47860620da722c7370dc5266e500899a9c870fd44384a0b905e282c4f249c594022712719ce33143d390645f8d0a9c7f22fc6814e3d8ed2223271dc7b71a3237fc44949879402261a71cc6bf1002375271bca0f12aa0d9271ac0db06b125664bb89589c67274438a4e318f2e0ffa717c20904d938b622e83649c570ccc4384e29867621c2713c3cb0949282e5068a0a9bf3330c4564ddb9c3e22c26dec34510e136162d28df8958b026404b844d158a36f42564d0b90e6342a572c09b01321fbc42b8ddb0f9236145724ac58132025c5624ca990c622b465489f09c4b0cd469f4e238ebe1caa505ca0b112538864578e1f998621f24f4c9eb13d1387656e8acd0c162b5270dc33910e1386622888ae9c2f1e9470ac6b90dc9384e42f836291ef23dc03c4e118eba1bf2707c45d065a22c46e88364936f26e44db4e0d8f4e224a705c017029636c2704c86f0a7a312c1fa86509c0f139437e8721099938163d186fe9c07103444b4c7590c6097463a89ec9c03373c38d4dff992a28226feca1519a20d2a6fdc5a50fee37e64568df7905e285e50b8df59432278a6f9c33507f137c607081289bdf353444b4ded912637ae6a688ac9bd31fc46f3c6bf0e293796192834a9bc704ac31c4ddf8182377a6f0c0db06b9377e26785ee9a8f07c464949519a8e25426eec79307fd376e04d809911721d8c42c4dd98fee22b246dc9cf11b628744564dd78ebe20826eac2210e2d236611088630e2e23644f74dd388ae35141b18dd1943a255650089549b9f28746e6ca01139d372e0f883529b9301f403d86a29a1321d46844dc7817a053a6e2c3031061370e1dd8d769b832bb46dfc7f31159)) (q (ReplayFast.packedGroup 6 0x2e247ce8bdf0d72269c50d88ad1b7e20045f08d0b17b93e9e43a83bd11153e966df8b2c9f4729dc5198a3115760c9c2e886b70d761af435c8b29165621cc7ce8b1b08a2100c6898a1d1436288c4a4895f11be0f7c77c8131026a232c480888b01a20e141a64ab7961a2adc5178f9c9f3f11747a08f9f16c13e867ce8e569f3f28ec5608f9d9f2619fc33e8f9b9882333c4524a278606289a7ccc327134d3e061e7888a9cbf301c7c08e5e9f2f3dfc09b4f95877a22227c0cf8116763e265a0860316793e061938f771f022ec458f8baf175a2eac67b85bb1706183c58083cf111621cc43a8bb31f122d527c9c8a3114e10ec6204f819f022f6c7c8c60317813e3e361850481f3117c07c4f8b921623da7c0cf811f162c947c6c60316413e2e2da83271eee3e2c5df8cf70c362e1458183cf111621cc43a8bc31f122d5a7c5c3270c12180c5838cf717120f3c445887310ea2f745ad8f898d6e3e1e7958f85934e286a7c1c1b311aa24627c0cbcd0c062ef267bc45119ee2a0a7bfc91118653df64c5852a9ef73dec1d3839f16293dee58d83a3166d3de67bc839707462cca7bccb15071a2c5a541c40315053dde7ba8bcd0d262efa7bac6890d1a2ef27b9c32d06c53dc6144879c9edf2f8c32c8bd69edb2c6c3a78b909ed70a5c7454f6990fa30443a88f5e9ecf168c2cf8c529ecb038c21a83589ec7219c2f484bf0c9d3d865b087ad16b93d7e5928f5d8c462c727adcb531e562daa7acc19903793d5e17582ef03c53d5676a87989ea702242c78f518f4229d414c4f4f961e2c2c7378afe9e9b068c0844f4b95f63cac57c4f49977e2c1c7a3c61317393d160d886b29b071afc6c14f4397be19645e94f359cfe3cd27a0c45108ba2d4273fc8b11e5639fa79fcf2b16c636fc5b04f3d8fe21e1279dc19f02993ce672b8f378f5a1b8a79acb691a8a2d3a799c9ed13763cc635c86e29e2b3c545fc87ad17d53cbe5ad8af91e5b18945a94f2b88ba22c2794cb7316d6189457d4f278b2e2084792c0850d453c8e015802906b53c8636c86a1866e21c234fc6a1010e1a7a78fc08300fe1a8a78ec83f108a1e6278dc5c90dae21c2743cf011d0d3c660d1810a98ef31dc5ef4f178e9e1d5c5f64095866e21c40eb8356806f025401b4f158f4e1edc5f44f058b8e1b2c272853d0be21e6453a864f0fa2301275aceb51e0a1edc789cbdb0cb22f3a788cb5d153e2cca787cb0501e62d62781cbbd0cb22efa780cf01177e18545834a1994323c0c4494f0d9e121a0c2f54f0b805a13941bc4f098bde05e42f54f078672172c4384a939b9219cc5494f059d6a3c0e44a840d1682196459f4f018c1a189c5814eff93e618345024efd92d619644f94efb897e13845574a8f802a0ce45474eb59c06224c3db8b429d0f2f8c5e4860f162139f65a08b3d0c1a2d2a731c40d0f6e2a7c71dcd1b11290de61a2803900760de268cc64f155e3326033814c956700f401d8732955f1e6453a87ec95572d944f881d906f52a9e3818a3f83a628fa551caf7077a2cca54fc1f119312a6e39b8b28952f2d741de8b089527190433b8a7500d52a3e06d8a8b86b60d64160820e950f171c29e85350c8213ac2f54a199432224a541c327073629fe0f8834a94f7113c1c7848494f314f42664a758f320ae43d04a7183620e942464a3f856a0832513c32d089e0e3c110836319fa121250ccb730cb22dc2506c73d1991281e39b8d188037299c00d4a05949e2832500ca4b140d27e65218a0493ef28ec50049f594da27e24f9ca5713ed27c653589f493db298c4f949eb948e27c24f0ca3713d926fe51789ea937b297c4f049bb94b626fa4dcca33137926c651f89ba92d7294c4dc45af90ee39f2046c8730b5d022e51589b0803b00744b54037804e00da021c0270085011601380448083023401780408027004c04540118022022a007c00f0115006e555801a941b2a4c00d4a07951e006a502ca870035280653f801a93f32acc00d49f79536006a4facaaf003527ce553801a93e32a2c00d49ed94f6006a4f5ca7500352786551801a937f2a7c00d49bd94f2006a4ddca83003526e654b801a936329c400d40818102006a03fc07f003500f601e801a807700ec00d496b944e006a041c083003500e601c801a80af25ac02b400792d6001a49ec96b127924864b5892080f326c403c498d9362263247cc9e111f123b64f088ec91ab278446a48d393c2234a478c9f911e117164fc85c491a327e4468491d93f22472485c9f9121524164fc890491cb27e447246c7940e1b1a4c5ca07131524d650389349207281c4814933940a24ca491ca05124526465008990934f283473149a5941a269a4afca0d12bd23fe50c88fe92ef28644d2496392ee258a055c9b9015526a64dc89a88b0727ac2c1486393ee218a4ccc9f510c526464f8886291ff27b443148fb93e6218a363c9bb0d8d23e64df86c691e326f436345c5933217122c1c9910b0502ae47f80aa80f323ec03c48ed91f201e202bc8f100ad23ae475805691ab23b402b400791aa001a469c8d3000d234646880068e8b1cfc3a28ba4990b1b646424e078e6e38ea087c38b021d35ae3698e0692d31adc4b448bd917a35aa633c03318cd39de01e8e769c17173c7054d65917a3592464c02311911c7635f871c99cf1db46734e7d867a39f2735c8771df5) (q (ReplayFast.packedGroup 6 0x18b48108bb11ac62e0c228840307363ee44584fb581423ed2810ca4b15a207c467b8b831aca2edc3a78d33176a3e6e7c986790cf63e6a02cc32707b2016472ac675114e228c16285c71c9e11dc72a87cf0fc601ac0b681770c9e17c46e4c58f1ca5016633a88a711460b1420083d900b22b546e484411af62b140958d13202a0f7a72ac675114e228c16285c71c9e11dc72a817700d631cc327901f815e3cea72ac2c50b8e19d472785f10ad213ac03584bf1ca9406e80d8be2a03b3344501875aa03730245d75019901a1ca280bc8af202b258c51150138ebe1da47f5cbdd0fee2f82333c6670cc6314226ec3271fd512de25b84dca023221c4458fab201e0f3c5848af90ebe0c24585500fa01a0c245a8500d97161d7c5c6500b8c2e2e02804c5c311a1401e22883a71bb540165d486251625400e5718aa118a540060f88fff9386251c3738ddf069d3ff65eb8ffb8c462e6a7fcc6c51fef17044d34ff5843e086c61a4df99bf221f27f9c9ff0eb721f43ad8b9c9fe31c0437e8fef858608327f6c30309093fae2048fe983da0d2a7f3c30314e13f965c083b916a53f8e5fc85a517453f864c886370c7232a436085490ae204c429589899312239a7efc75f0ed23f042d28bf28227044c7ec4fdd97762f947edc60317953f661508bab1faa2efa55bc8b1156e3f5e2288b849fab185c5cc4ee796b63d047b94da1870a0c9c1ec83bd079e2d645c38f351e82100c50e8a231292255446f8da11c990a861508baf0c0a2e72150c6031dcd044e0898c1b05423f4e5f28fd19f422f2a7e7cd131df23f3646f8a2286133cac22e838904420c22150c2a11f972d047e4cf4b16790c266e88f7285433ddc1ec832705422c945e68bbf0b760c245c4845108060e6c4588a1d144625244c888df1c9a1ad465c81e51f8b1f647dec7690dfd0c2656e8a571f3a2f7c6548bdd10e63e047a442a1864e3ddc1508b2106122874511894912aa373446f8fc5170a1144201839b090a3934181824b1f793f1656a8a4f08fe3e745e28fc5111e221c65a838510e62d5c5e1845d18b93f1639a875f17862e646c1862504423f0e7d58b568543182c3078b9b064e17442dd8fc3170211442018d13143a286c511894912aa26444af88df07ba0f7c0e78131026a3f147e4888f070a12141a682cb0542034448389390d7e0a127e4c769174a2c747e3c303073612127e2c403064e3f044478887070a21cc43a84851c9a2ca45af824b06c53f0e5668ca91f82223c44383cf10e62c2a7e0c75f17413efe1e7888e9f7b2f1c1b1876916ae21d44434fbb8712317265ac87519693ee650e8a1b144625244af88df1f6f0d341ef8ef9090e055405081811f6b04e40688905122532a635f880119513ec650d88ac9f5b16542844acd9746291c5668f9c9ed31b243af88730e51306e60d8e5f983e2f22184cad5149e22c479588ad08a22d5c3f78b851f3a2f146df8801178e0c245e14c1b9a6a306c5f14d358c1a3eb2608c5c909ca133254bc6c90df90c263ec875d0d9221dc37e88510e52139c2c3831c82273ddc1ec8e5f02262fbc5938bdb16862f045e783270b7630445f68309143a288c4a489551322237c69a8b8b08a20e6c2018ef91c9a1214125836316ba2a5c69c4d3594b62b847ce8be90d7e2f9c4398f8115b3183c584430994b62b844588f2b115a11445ae8b8b10ea0ee47ce888917d236fc4008beb0ec62f9a089c3d91cbe044c1848a5397ca1ebe601860d17950c267bb83091792293c5908a4d15aa2b4c5488b3d07461d447b481f119ee0c9c4fe89fb170a270c4a38cc11f3a0d2c45888ad178a102c204846108be1ae440286e518661ebc62843099cfa3ddc19383091a6a3ec45288a9515ae294c5918ad917ae07c467b83a30ea23da45c389fd13f63e744e1894719822f4c372834b116222b440287af0f62102c7d9c46108be314a7d8cfb10c1a2cba7d8c3270b7623fc4fd8f691f5b182c5d34f6987463da269ac3091eee1ae47d68abb14662cbc5958f9d1ef62c6c7b484511a693eb667b8fad0c1a2e4a7d6c6b90c1a233e5358af11f3a2fea184c3271eee295c56e8b25179a2f8c67b85bb07462e247b48f9d13fa2f7c35c89a6822717447bb88cf149e2f2c5908a4d15aa2a445de8b3d19ee07c41938b851f3a2f1435c8ab7143a2714496894912aa26442e185c106122d5c22e838906c60d94726834f0432102c465890102260342184c6b9170a07c45698a4d10ea0ee47c0888916061cd41d0830917312ade79588ad1b7e2d5c4008bc710ea0ee47d48bc2919f174455b8a51152a294c5918ad9167e2f6467b81f1064e2e1c7ce8bd30d723eb450e89c5125a25244aa89910b7a16fc4678b5908ba0e241b183651c9a0d3c10c80f308163ebe06888d3120d233e35c8b8703e22b5c528887507723e044448b0517361cd41d08309807e34cc3728e4d04ba097c3d787b108160b3446783089f5b3cac4568dbf16b220045ea887507722f447d4c76311112ade55b8fa397ca3e863058ba8956f2adc7cfcb411e97182c59c4ab78b760c9c7d4860b0c1e2adc7d189a7143622c47a584511f552ade1938cf71f563d2c50e899117021ae455b8f811c3a219c4398e611f413d2e1ec88b11e5622b479a8f9f1e9620047c0887316bd3eae43a888b07720ef457e4fa9864e295c56e8b2519ee) (ReplayFast.packedGroup 6 0x2b9645282bd080207b40f381f10fde0c9c3168f7f069a031c5e08ac5178e0c0c3f987ff090a25bc4af83df07ba2b8609c8c9b05092b163b48852953b0f6479a88b110ea11440398889077a186c57e4a638f9e1f645c78dbf172101ce5c5900d0ed21fdc5c8405d83e2298c02e84610d2201ca531c24f1217298c4858ae115ca1f3c57687f315d1298e52d87cf0fb2298c3f98a66921728ac6b18d6518820bf65f587f317d1093e301825480bb18b4127868f0d1a0172127ca2311be286c4af8a1d03e20bf45c5824f0f9e1f64184cb8f0fe62e42127c1f117160794193904516a2403c18486ff0d922e32030cf8d049e1a1c348868d153a242c4578c3d089a11446b48ac5209a0c9c03087a3207a252c4a289c713d2351c82080090016003451d8a5f196a1d8c39a8a671b4a27aa820c0611456310482084750b6223fc35c8bc4a083228462c82bf094e186c514503d864e39341a784010196229c51484a7057e412462c4a29879e0ee457c4061914a228c21c806092170c9c50e8a1f138a25244f48cb11efe137472684010806229c4528e1d0cf640e481e8a29121540f650e89491c9a100445287a30806229c70e89c520720c9c2efc5df069d2a767c681f1153a22bc61e8d69158a41326b4c8af08a23a046b0c61b1f552a767c681ed03e2008c127868d0d1e1a4450e8a1f129227a47bf805d04aa28a45158ad5121528ae33d8d6094531e8c5148a2b14b61f645338d692075242e6b18d651aba40f212ac8a5114610e470e8061949e316202ecfd7143a25247bf81f10c5a01845c28a2311be100c2438485011e0c0c02e8a9d0fb22aa2030ca1d12923dfc50d895f12aa07b40f381f1064e18b41ec88a51146100470e867b069a0f7c1ee8441018e032c09c806112262454488890b127203ec1b282550cc73eac5a842559446237c50e8dcd03ca121c242808f06060bdc125825518660a146c18a9d15422aa4364875f1911093e7c68327115a287451189c51292237c26e824f08c2407c8208e4d069e100445388a51c3a1e8c81c86630bbf22f42ef504188c222b40398f9183e23874331cf91207e358a039c1e703e2288c46f901f00e601b450e894909ba3dfc1938cb1144226dc50d895f138a2b245c5904120721f3c3ec88a7171e2e442009035069a0f7c063818111a223ac33185a30d65410651188df203e286c4af8a1d12aa0c9c452904508022d441ef818906c9093e7c688ad143a25247bf83271962093c22e9047158a413c726834f0802229c452867b20821cd445e8cb52085413e0f8904da086412e43a8caea0933eac51d504788be18b44568a1d1436257c51188df05fa25247bf89c5064e2b247a090471c9a100445390391149411e5428ac7143a25246588a1f13d207c45c590450f461f645c88f67105e09544195045943a25244528401069a032c7d5424f8c5a3e344568a1d1436257c51188df05fa25247bf8327208e1004726834d07be031c09c8913201610e421d8e1d03e228744a48f7f064e32c450f89e9049e316482490451145093e0f381f103ca28744a48327196200b45148a5b11a216dc4c8824f0d6a1c0a824d03d18b2228a823c62d1f1a22b450e8a1b12be288c46f82fd12923dfc1938cb1138a229c4528e1d0cf640e4127834f20821cd465a88bd208a00ac0168a5b1476359c1848a5ea08b34046b18d5c917b1b7445e8d5ca0831e8c50e89c52082177e2ef86ea849f28744a48f7f064e32c44aa81f120821cd41278cb51ee6410e5ae8a3b1ac5410650f89e9207a40fe30b8a46a07b1e8c6808d63153a2b7c5f5903b906220bc17c8f66a0731e8c33d8a4318b2310468087e5171e2e445c586b903e21d3c37242fd92923dfc1938cb112aa11442018cf71df21214726834d07be0f7418182f705fa092c0f380c702723dcc489891512720a1481a88d114fa29cc54e8aa910ea0ef481bc769111140d62db86c5132140ce62090318db20a343cd501f880606b42434fef9a722c5a7bfc32708161ebe066834c80bb288c46f8a1b12be28744a4832708a2100c1ef83dd069a1214050813905963dfa02cc11300b201743d74dc18026003c01d4d33869a055c1ef4c738e021bf40e88fee95e3244449a828507c2028409c4ad18d961f4c38148cf8d921d7437f405d80ba2b4223bc7b90b4620ba03ec1b30d6501762e386751c9e31cc02e83a307362bc45c988cf08ea358c6b2868717da2ffc0f88f171a6501766398675114e228c16284010b8e393c1ec901f1b821a1c23b8d7b0c92017403e8af1180a253c2f88ae1205f1f3c7294dc198e619d445384011146171c72783d9205e40c44a790331ac61f3c3ec8dc115d140ce2e386751c9e2b847ce8d6517d236fc5f5494f83e21d444a78e4ca063171c33a8e4f15e2233c6b28dbf17fd40be33a88a711460b142e38441205b05dc2f6502b83e21baa80fc675114e10042e383271f4b40a450e4c738cea229c20088a30b8e393c19383d915762cbc23a8fa5143a40a47bd843b199e31cc2b4864f203e17c27d2c6750b8e393c55d84750d0e22c42288b1b1f3a35947d28b2aa0532524813c34d204b03042f64059822601647e84fb79446237c50d895f143a2524193845108063eda02cc05915a32c7c56890238d1a2eaa810c2d719f13ee61dc84a688eb229c45184750c952b465258ad1064e)))) (q (q (ReplayFast.packedGroup 6 0x137454e827b03ce239c1f08933050a2a443be8dac9a6b2e9c3058bc898ef171c2f64c09821a3a1a54eca1d12c2380c3348ecb08be1184193840d1c9a137413d81e718a223bc1f08c3312761a3c14288e91159202e69a8e5e8eb7393426e81e718910b2627285ea84f70c9c26e834d11aa028448a813880bb0c9c02c840d153a017452a8adb04f601d45df85b30d36357c458427b8eb62c9456e8adb14aa18b4193840d18ee0b24604838507120e6c1d08b5b17122c1c43a8bbf0b66202c4578a1d14362644670895f0d6a380c44a83df07ba19b433787a30efe09e413d88d517be312c48a879b02721e7c04e859113e60cf46b88010901721d43ff880b17c23ea45ee4c0995b62954193840d1ac230244574d61864e10343ff880710160b5c5f08bdf17ba0f74368876312c2258c4a48a151c9a2a7c44a81e51c0a2f6a63bc75b164a2b6c52a862d064e10345df85b318ee357e50e8a1b132233844af8e03112a0f74336866f0efe073c15288ef12760a1263bca9914aa2b6c63b839b17120e245ad840d115e33ec476807911e6245449d8cb31c062254336866f11ce1f045ed9013196932ce1938a0f141225244c8895d07be0f740e78783050a01440f68139018e0d4263bc327081a2b9467d8c09943a286c4a48ce112be3dfc26e8e0307be19b455b890f11cd2b96193840d11da23cc48a8ae51c062254336866f11ce2bb626e82a519662512572c327141e28244a4895d156e0f7a3adcb25064e10345f183a3129e2f6c3ad89fd13f633844af8cc1112a0f7445787a30efa09e43f78a470f362f7a3adcbe30eb62c9202ec327081a19947018a0912ba33041ef83dd115e22c4689869100ba185c30d8b1d141e18b42068ae507120e6c7e14ae585ae25241938e4d09ba0d3455b81e70bae24544c889390f060a1256ac0cd06a12ade1938f7f069a031c09c4a9d80b21174228805d153a2adc5ad4ac593a223ea55bd04b17112a76228845d153a358458b4a9d956e0e84228845d15392ade3328e03141e2524228845d064e10341a680cb153b180c7e14a679f562be2089c28507c101661ec811300b22af45a68f891caa2cea531c8730e6526ce35c8b46917b2d243fb8b448b17162c18e46ab914e22943f28c588bbf1af435d88cc80b3044c1ec805917ca2b742ef8e55175d177e5928adb15320c9c31683d90ba21aac5c4845108060e6c45e890b15060d347268bdb019607945838bbf0b66177c4578a1d1446264446f86b51f8a32e22efd0131366291c37f85df0f9e1f644398c7717c1291e36486cb14572f744008bde936721d47ca490b8736100c2288327128a251c4ae8cc112de0f7c1ee88af1162121c0c682d70b02055447988d7122e26cc0da86090d3922f66048be28d572b7452b83271ac62f6c0f88d651abe3e6c5f087a317be1d3c35c86e5138223fc2d98bbe8cf72f843f98bde80bb1744603405980b201747ed45b78b6e16e446646638d961bfa07cc46101f1017602c805d0225177e6438017003217346de447591fe2704372405d80ba186421cc617174d0956095864a849f0b4416d825880e70d947638f8b01f50186489891511a224e481a828480bb0c9c7c6805d07120e6c1d086631456093c030868d15aa293c6b2867b1abd018670e83271f1a093c12a8061121601cc4e08cc10c0628ac5278c41156e2f12030c8a5114610e4030425587420e6c1c481f104a9093e51583a107360e241c2824f0bbe1a1c3468ad504aa07c403989c1198222bc2268a4f18822f1435c88ff0b6211d44508c59057e129a2efc8ad143a27141c4839b0742093c70e8f9100e609567d5904280e71e8c51588bd0dd61b9426b86b9148e31045d14061a07e316202ecf8d00c2017403985df0d1a095456a8a4f1456359433dcc4115c9177e33d890b1c3a3e3433d87a3064e177c7958a63114e10047268a0d12961aac4e38a9d1f26299c3a78f6d148d2a7679f8cb50e6a1b9437586b909ae2e8a531cf8d0cf6177c30188b1089a3cac3d1847f207a252c4e38d470d56293c45088b1089a28ac62c8c41057e3ee479f46ab9aca297c51d87631969177e3d18327143a27144a485de8cf722944518401087238747268c59128a3304795904b147501ce7c6806100ba387403986870d1a22ac5318a9d12e219ec4538401170a1aac243467b95da1e8c193867b1936100c5068d691a02342c52f4a6387b21fbc19388a511461004738867b1c9a11044a28947057a0adc4ae896f07be04ac81c8ac514c62f0281cc7ef1ad22e443f987f7171e2e34807c6d10f3535a62428303178d298e42988570ec60c742c286510f3a16c472b88fe80e738747c6805d00e62a7450e88b108a2326c33d8d6914c62e2a6b4c8a7080239344a589c71f1a2a7450e88b108a21e8c1938a0d1ad22e327b6c4d70dd535a63d18d0b1eda1bac26b8b809937290c6808c4106112a764e289491c9a10042019039114d01ce1ec88a5080239344a28cc11e6a22c42288d6080bb07940f8805d1216229445184391c3a31640168a5b0e0a39743af8a670fee297a02ec05d03e22a74346869100e62bb65e087cf0fb22b965e387f3178901ce0f881e50fde0f6445288a30cf6110415e8ae5171601cc56286ff17221b24574c7f717192b9645282bd080222ac34681f10fde2b944a3896f090a2f041818ac5178d) (ReplayFast.packedGroup 6 0x2aac32c86891c06283c5048a1312ee33044db8a2d1ae2030c312811715121acc0498d051ece30cc36288cd0b823f82516ce03141233040608a9f11220f645338fab20223cd44338a2914592aae228845d0c1b2d648258b86876f114422e844d000e0c9c20688911ffa19647018a0f141225244bb8cc1069a03043068c0917262d9434488ad0fde2c441db8a2d10d616c4433886f0b96172431b8991155614743c087a117f528b62f685ef0ace1a0c01b8175025118363068c1c800f0c9c2068007135e294454a8ad7175a19947018a0912ba33041ee88af116233ec16b869115c926be32c86891c06245e6a688b0800f117422889af000e2eb45aa8b830cb21a247018a0f141225246608a9f115a2ec465a875f0ed22ecc3fb8bb6800f114422f8461064e10343328e03141e2824509894912ee33044db8cb11c9a3dfc26e834d153e079c06380cb145a1a242da88ad0c6e26442bd87810976245c295898f00ae29bc0034917809a152435986170366245c54488f2945b032c06386651c0628244ae8a1113b6114422e8a9515ae2d6428f8875202126be767845f08c20c9c20686651c0618645078a0917ae29a45568aef129225dc66086890b6a39341a688ad0c6e26440f380c70af612ec61a49ab8312029c09c47098d6e1cf437345c5831609ea052c0a1014a0f844d382d50efd017602e862d00b217145928baf0b8e26ac363838907460e6c1d08b5b17c61c245c446c795b6295454c8327081a1b1c5f189ad141e28244a4895d19820d341ef88af116233ec0ab80a11ac2063467c49ad864e103470188950aae2bb4338815b02ca0f7c1a6894912c11b1e5d78adb14aa0c9c20686c7135a28244ae8cc107be063445849ad864e103470188950ca6155c57690290ce225840ad83de935711742288b5b171226ac1d183a117c61c263848b06935711445c4845d16b61184363904b17c519c633888d513591b1e36388f99fe6283a363cbaf081a253c56d8a55064e380c44a8653205225843638165203a0d32363c557064e103433889ab135e26b4487805709ba0a943da894519a20f84501813910fa000c00280a90e8e23e447f45c580ba18b41938059081a1b1c2e28b1f145a0e1451c88b1143a286c4a48ce112be380c1ef83dd0ca604ac13c8f5d165e3d6c57a838b1fdd3d6e2e3888b0bda17ac432886910e621d47b180c101aa35ec32789b91eb60d427b6c011137128b65188ab9064e10346998a2d1162287450d894919c2257c726834d1c060f7c1ee82a3038e028433488eb11de235448e893b122a07dc09c8d951a6b01d41424a2d9a6629dc55c8327081a1a443478caf141e28244a4895d19820d341ef83dd115e028481045c5864e103451685c5070a0e241d1839b07421df44588a1d143625244af83df07ba338413c812b0b8e0c9c2068e030ca634d44458fab0bda17ac432886910e63d8c57c80c101aa35ec327835113ee3d6e2c781e50d46078c04282449cbf0d4405080d08f0700444f8477d8d1a3f0c3be45c5945a171c3168327081a34cc7028a0f141225244ae8cc11962393426e834d07be0f7468988af1162079c05082d70d2204e44898915120a24e406882850f0626442e2800115a635a2702c327081a380c3298caf1f4a22c2699c327081a34ca657c6a51c0528b67678caf07120e6c1d08a2c995f0c9c2068caf16aa3814699cecb141e28244a4895d1a6538165678a490c5a0c9c20690231162287450d894912aa33844af83651c060f7c0c4866904f532be3168caf1b7b344c5d54caf90ea3edc6578b829ae33b2c68d8ec29ad31a3c3488327081a35945078a0912922574660834d07be0f7445780c3204135963478691064e103470188950cd22bb462888ef186627746b288af143a286c4a4895f04f60f7a6b2c327081a201c16b87ff07ba1f0c4b08949153d2bb61938aec8d8f117422886c71ac72c5c58d8f5f20962cba51cc68d16411b1e228845d00ba016436383a11472357e7d58d1196ae182c5a94a9d8ed232d251cc05900ba28e43634a738f6e3a2251cc3a31a69202e0f683508efb1a345e446c788a2117440586c7158e412c55f46c79016114422f845d08c218b4193840d0d8e25246588e4d09ba0d340f380c10efa3b0c312811701862e5c2e385ed0ca6380c5088a091426276c4ae8cc1136e2a2428f86b3115a34147b38c330d8a2004578477d88a2117431683d914721df44788a0919823eac7e1860b1eb528b67d58b5491e310344a48e4d03ce2a7c193834d09ba32c422f84611c063b2c44a866904f6235447588e7120e24cc47980d1000a02944c8877f07c2258c51188ad1a5223a4478477d88ba11443468fc28d8f18b44b08a0f143a1df4701894b128a1a9446e8a2d0c1e18946888a91115a114422e862d0d8e34a43fe86c58d8a21d47f2888a945b114422e8a2d08ba114451c88ad0c5a1b1c69487fd1f561b165b18d0b16bd147e22f8461064e103434788ab11ee30cc4688c5115e2147c3d986c50f091dfe3bf82848d8f117c23088ed1866245436345598ab20c7251cca8514fa1c245394a2d945a290451c870990ea3e02363ce030cd2103444a8ecb08be11841938c5111d207b415287c105560f8409c80a90006001447f86c70e121c3c12c477d941e380c334840d112a3b2c50e896108be11841938cb11c9a)) (q (ReplayFast.packedGroup 6 0x30163058b849593257c1938bd5155229945c8845108060e6c2438485069a39341ef83dd09ba06bc17b80a103ce0344480893311963fe4142460d959211443064ac9800e306c559c8bb15572e14536c60b1701202e5ea8cdb17211d5e22888b08817001c60d88bb0816288c46f8ecf17ad102e1d088b91176102c19388b1115e33ec3448691152a2b5c5c38bd508063b3c55587ff12e223b44a4891513060d340618138881722ec03dc45117ad016e7e8840b0b8e18b460d85d1064e001c45d88b90cea016c4578a1d143e38b44e2894912aa27a45c88c1d00f62bf42f685eb01821d5c5a8838906c60d3c1a6824b080236644184757899e21d41de888d1f16202c1a8840111521e8c37a902b171501ee19383d90742043433a85c70bda17ac03d80c1157a0d3c1a6864f03e210042c78b8b205e22a202dc675000e306c45c88bb0b8e18b42e8832707b21fbc559875700b62874716894915922bf45a883890bda030406f834d193636e202dc5c70cea393c45886870c9235ec2f685eb0ab612fc55e80df01aa30140a6805b010e01fc8198e528eaf18b42e883d90eae38b4536475790ea19d42e388b11a261a1c3248d7b0bda17ac55e80df01aa12fc1de814d140a06740cd87569567001c60d88bb15662f5e3128b80956719d431685d11c5a2aac458812b0d0e35ea536cbd71721102e60d800714da287450f894913d23c147e8845108c2171c19383d9117622e433a8a411e822b1c5428b91183a17b40608ab30812202c1a88401081622a43d1903a9017094c41a85a517011026193840910152ace52187ef0fe62aca782c007183629b450f89e9143a25247e8845108c2171c19388bb117219d47a08b9110ea3c1457e83bd0bda17ac44680c11f170d341a7840103e222a437a8b8a9e0b171c33a8c1d150a2b1c26e832719620f644c18bd720761e8c4548401204d30763ac8b8097af21d452186750b8e1fbc3f98bd694db114422e83d914da1a345c288bb17952ace3fb8b8f15662e32536c5c7115a1fbc60e86731c3a19dc33a8a6d172a2d9c03588bf10ea30046df87f717fa2fdc368887114ea0cfc19e853d13e9307645687ef0b8e393c7828b951e6a22e443a8b911b7e2f5e3fb8b8f171a1b4460e8871067e0cf45eb89f89f13067c3514f058fde171c45f88bb18022d9c6df87f710ea2ff45fb86d110e20cfc19e89f51a333c1429e8d19165f2cbc3244f638f8e1bf27afca3f0dfd10e621c8bb89ebb173c19f88709abf196c6af452398a2239c61988cb0ffa148c2c14f5b97f61ae45f64ecf88a23afe2018ef89c5b0e6c7db47a98b421ea44174da1867a361e36c88709acb2af42f64d63867a31ba6afc1310c71141631c854d0c7900160688005013e14143004d39864e251c4d2835101a2001409a852b0c7933e64d2863c956721dc36885c70cea3074438833f067a2f5c5594c1d90ee1b442e3867510e2192419f833d0a7a2aca604c19f017d2f5e7a9853d0d462cbe0cf864e80fb3d9c03e41b383662bb64768918957b05ac05780e495570c9c2018ef907be257c4b7407b8b8e19d472785eb0bda35ec32480c102d602bc0a684bf0ab60d34043807b0802150462088a894cf1f3c4544a478aae3142516c9350509260e193840b1b0d001e0038fca881f103c44a82a507b9253e230845f186523e61968e2c8efb11441db4757867a0df21dbc4070362121a07ccabd001e004c00889e080bb2d0402cc68d1679001e02e8059000e0e1407c8b25164626bc22e8b171ebe34e459740f9800e017402c838907460e8407c8757135e0edc5eb40f9800e0e841d1838901f21d5e5ad8be31f4e2c1a07cc00707420e6c1c48d5f01f10ede5ac8fa7160903e6003839b07120e8c1d0805900ba1df422f8461064e2f5c7b78a69155a2bbc7018a0f1412267c4bb8cc1115a2f242dd860b132218dc31c857b097604d461988f701f223344c18f8f0c0102963328ebe800f017402c8007164a2c8c4d7845d08a2358a003c05d064e01642068007179a02941db894519a225746608a1507be22c43178e02876f02941db840d1c9a137454f81e503ce2f6c3ab875b979a2b6c52a8a99064e10341ec8a191c061e8c2ab866111d63ddc5df88b10b76287450d899112be1ad41ef86ff026a1d7c46886c117b91d5e5048cc10c1b3ddc45843b7979a0c9c2068be3129e2f6c80d88f91c0618344a2895d076d18362068327069a030472681e507b2286470187a30ca6183443e87350d8b17b443586fe8c1b27f44fd895f076f33041ef862f1161029622e845116b62e248258be3203a2f8c47c840d1c9a079c0f28327069a13745f1894f17b62f3422f846115b6295454c83d91432380c3d185570cc231444778c331276277434a83b7014a1d6c7fc87c30eae1ff46fc43b793fa286c43e88ad0e6a045e52386fe814b257c052400780ba016408b8d33135e294454a8ad71ff62f5c003894519a2330450a8d651161001e4d78ad7152a29446998007064e10341ec8e4d09ba079c1db8b051ad222c450e8a1b19c2257c50c8e031c0a0f7c1ee85570b6223bc13d8991127601d43bf43b7935e0edc5048cc11a262ef21dbc9af15ae2a545288d331c0a35944338da11115045e22e8451076e045c6688a151c0619643064117800e0edc228845f08ba1184193840d1962393426e834d03ce) (q (ReplayFast.packedGroup 6 0x268c6998e05141e28244a4895d069a3ed41ef49a387362e1228dc3a10a363812352c5c71eed146e19383a11ae21a242068a0f142a252446f86c5076e2b1c5428d68809f17442068327009e146c4d788b1143a286c716894919c22e1c70185c70ca638142f68385071203045a8835110ea07c444687691715146e206832708c2117c2288f4114822b1c5428afd10ea0ef444687350ed21d8c5c58b8d170207c435b807b11e62acc50789c5129226443738351099e03042d885ee80f7202427d8e331a51013e2e883a100f626bc4588a1b1c5a33845c385c71c09000660d805b000e00047bb88bf0a36013c49c868d0d1e1a44344840d064e2b4c54886a51c06283c504894912ba33041ef83dd115e1ffc3f9807911da24ec48a89a1027201440ab828503ce0d424d0c0030142102414249398d1a2f1a027c68d0b8e0f64226845d115628a45e38a91009e380c50889e912721e8c3d387b70b8e2d5c5e28bc110ea1b2c438833f067a28147858aa7189524e6346862b105e16945cc491985fe1efc41846c58042008c1a8462b8e6a1d0c564888c809f1a3452686a70cd619a456988ab0d1e253c7d9804f1b71146e3488689117e103419383a11ae2199c28d8caf141e28244a4895d069a326426e83df07ba030c0f38139122a24e466088af0ffe1fcc142451b87420c9c6b8840d0d4a380c5078a11141225244ed895d19620d3464c84dd0186079c28d86251511146e346868915a6147a027c2ff0f7e252c4f488328003016c000804f1436338448c8e02809f016c000804f006a00c454a86591522380c2dd8a0f133e1802027c51b115a1ff4458845f08c236fc60d805b0002001c027847f0ba2103443d83270d8a283c5048a13129225744bb89b7123225f44c3815591da253c4d18935131618ac0aa81b28c571acc2d285a30c5616ec4c88637097614aa4c3c093011e1aca4becb9b0c162ef248cc6591736202e3058f028d8b0f647018ecb143219a432c87bf14a22b5c7d9451b800e306c45f8ab6809f22fc1d08667009e146c50d8ce11c06183c781451b8742398c79588ad0fee2b2440544df8cb2380a027c47f081a0c9c1ec8885009e287450d894919c20d3464c8e0314323ad406081e50ca61e8c362404f9e5618947f240019836001c45f85d100b610342e389191342287450d8a1f138a25244c3899f1b9a33844af89e91c063b2c44a86530cd229cc3df87b71e0a013c01a8a2514de000401788eb12fa2a2426f85a50eb2146a027c40d112a1edc3df87a70f46380c33486531d96171c193804f1c0a0f741c485ed01820d4412b825315c21fdc356883495c3171c32985ed01820d440f38023159222345708c9b10692b8613c87ef0ffe0a1449d88ef15ce403c571404f881a22543df85c71c06194c765832708c2117422f804f149a17b47b380c1069a0d4412b8253106a1ff43fb8ae0809f117c22e84610b8e103419385ed01820d341a8802304a63d9c12b88350ffa1fdc564804e9ecf024c7b34f05870a28a422e8e0494e70c9c5328aeb161e0f3c2f680c108120d341a888ef0712095c12681f113ba2d8c5f587c310ea360c446875f17e526864d08a890c162a424d0cf2b145222c422f8461115a171c45f847f10f62adc6df87fd0fee2b245398ae1141e2824509894912ba26dc569845f08c21744206894f11e624d44d08f8b0cd63c140aac051064e05740aa83511f1b0f840f382849f1723cc4d085d1036636e4782c6b30b4a18aa6dcc6530cd217b452680c10812314264dc5a51fbe2e7a570cac9111a10347018ecb112a19a43df87b7149a400c3af8bc0959321cc43a8b5e94e73cac51488bf156e22c445687fd0fee2b244cf8949138a013e2e8888d0e6a326c4a78ae112f6013c029860b1f822e7c0f88a729937182c5654ae1911a1cd422f84610ba21034193894f11ae240c4c2860b1f822e7c0f887b706a21b9442e8004959322b43fb87fd1162117c230840d141e380c76588950cd21efc3db8ac90c1622344398ba095932b2452c875f14b92b26801875f0c162e7a55bcbc70c162e92559c40d1c063b2c44a86690f82239a48cc5c700b6103419383a11232287450d894919c20d347018aa98182194c2f649199836016c00388bf0c1e3cac5ab88ad0cce1fdc1d08e6310ea0ee4405c625111a3f045cf46678c4a2e92205cf8d163d016e02d8061963a182c590405b9836001c02d80611fb62eea13fc5a50fee20ba030c327117622e4030827f13061144201839b060612144b8896f12da25244af8cc1069a393426e83df116222bc67d815703ce063434487ff0fe62a5456b8af1186509fe1938bb717aa2aa45328aeb1722202c34485b50caa11442018a1b19ee269c4af89a517d61ad41ee827f0c6e09e45fc851d0f9e1e7a030c62d0816287450d8a2312be237c0308c9b130501f661988ed0cce246403e406192920c9c5db8aa914ca2e4422884030736407c242834d1c9a0f7c1ee84dd05ee02840f38061156d102e316832708162acc348898308a2100c1cd8303115e12143ff87f312e225bc4a4895f09ba0d3472683df07ba02840ab81e715c12ace45884511307402c5c1440b972211446898bc680b7016c2058fd08c1b0e844c184dd18a1102e2e88c1b000e22ec45c840b0c1a287450d8a231292237c5648ab31937114460ec4031f8d) (ReplayFast.packedGroup 6 0x93649a8a5515320c9c3af8b9d17ba13f438a871b0d821b0c35f824d119a0a141a880a107c1031648c8461081a2b6c52a8a99064e398c1a68c9917b6079c3af8b9d17ba095c27e87150e3603143608ff484af117c230894f1f661ea457841138d4a22ac22e8b5b10ea1134206832707b2194c0898b070c5617b47bb80c104a222547488a0f12920d34129835084a31e9c3db8bdf04ae2f6a089cb9d0c262efa02dcc1b0ba2001c0008005118a11745ad83b910ea117c2268be117ca10345928adb14aa2a6419383d900b6287450d8a1f129233844af8e03112a194c3de87bf0f4e1edc5ef8bdb173a1d641288b07111a404c3af8bdd04ae2f343308bbf1f66239c27c859d00f624cc2c186c30c6a044a12bc6cb0b8e17b42f5887101aa0cf4785425188be11842068327074218347618c99069a253c33888eb03ce030c2ce88d109ea148a02dc45d16b621d42068b2515b62a6419388ad1b7e1ff44a7898b173a1d64446901317b607c43db8895141e28244e2894912ee40ac3728351099e134426a885d018217cc2f7852b0ca6171c31b8bcc800b2c9456d8a99064e0f6445d88b917122f842288403073632e44b8896f12da25244af8cc109ba39341ef83dd116233ec45781e7031a0b5c61987f314590006000840b0002016c4488c1b000e0f6400289af04a22cb445f844304ae22fc58d8b230b8e17445198abb081a0c9c50e8a1b1f6e2524670895f070a0e741c38e03112a0f7c1ee8af5162e194c3d1812b04f221d42f685eb111a030406f884d06a20794163806b0ab6193a128c9af04a2095e6898b2084a32c8c2e38a31157210341938a1d14362524670895f1c063b2c44a83df07ba103c32986690f461e9c3db812b04f223ac46a8b2b164e247448a86cb0f3635ec327859104a204e400180a103ee0d42128c17f0d45001660d800114ee2ae402d840d10f6001c230845d08be114458b8b1b10ea0ee445f8b2d04a228e444680050e6a380c5078a11141225244f48cc1115a1ff43fb88f3165224fc4ad875f07562c745938c990b4a1edc0f98305106d0946000804f8c4a2c72002cb2d08ba2c5c228845f08c2113453b8a31157222441ec86530cd219ac32c8b230b8e001450d8a1f19c227a444a87bf0f4e1edc7d98f6711de2cac59387fd12861b2c1828871106a0cfc19e8f0b0e6a3fc2002c5c7165a28cc4568dbf0fde1fdc5958b290da221c419f833d1a320de2000c05b081a306c1938007000200144d7804f117e09443328e031412257466083df1162344c67d88af031a096a128c9af17060e6c7db8dbc809f26bc206804f04a21a44347868d04ae19947018a09198222bc12dca9115a601e61938a0912ba0f7416b83df141e2524362807911da30cc49d8915196616e42db813903ce2b5212bc04f2046094620683271162287450d8a21129233844af89b70d8a380c765889507be0f7420788f10cd2199405287a304f223ac5db89050f4e1edc5da8bb10d96312c3cf853502aa079472f415589d21c0a027c9af081a0c9c0aa88b1009e199403e81ed9a36380a027c3a1009e0c9c6b889af14922a346b441558742013c1938d71081a287450d894919c2257c362807d19321374701889507be0f745db81e70cd21e9c477827b127634d2002c451000a260a03ec3a11afd001645f80050d1a01f45d58ad315221a345e38327081a380c50789491412257450889db13d222ac0aa81ed04a21efc17f86a9106509461938e03141225742068461019a1a3c4a789110d12031c09c83e1141e25243628a1113b6147c0e785d7132107b61a8825704a61aa430b883517490556193840d0d8a1a2464c834d09ba3dfc0f380c70a3d01f63328baa80ab346c1a6404f8c362b3a002c45d081a013c5148251142626dc47880050cb2261c5048cc1115a0c9c50789490d8a284c4db897712ba114422f846110f605542da86171abe264431b807d0b8a12ec3c080551efa253a0aac8ad1292114422f8461064e2edc6df87fd02a900164c38251142626dc4788a09198222b44ae8a0f133e2524496845108be1174230840d064e12dc028805503da102428d8005018e185c2e2894f11ae23dc0d98911132e239449386b3027201042d483e10fee0bfc415827d0456096a002c45108be11845db87fd0fee253c46b81b31206261435980d10b4a2eac2df80048a37117c2308665176e1ff43fb894f11ae240c4c280d1175616fc3058004896f094450989b711e2282466088ad064e103450789490d8a146c77489a300a603341a881e703e2185c25b85c5129d12de4cd897b0b6e264425b85e2934722b4193840d12921b14228845f08c2185c03ec5c500fa2e9228dc66b0a35261e5468617151123c65678665130d17163fe8ba48a3719a43328fb30ffa2eda128c45f08ba11842068e031d96225433486650cb229245678a8d16aa2edc43a87bf0f6e3d9c7d98bb10ffa22b450e8a1f1b9a23c44f4862b111a20d43af8b9704a22ecc27d871a809f117420683270742013c5078a091292330454f834d115a032c5aa8bb7176221d41dc87f717661d7c446404f864e0e846b8845f081a380c44a86690cca19645248acf151a2edc3d387bf1f6623bc3fe893b115a287450d894912be32642e28f8c8003016c206889118360c9c00385d10002231402786890d221a347eb86a50a36))))) (q (q (q (ReplayFast.packedGroup 6 0x57c24248e191c227ea68cc2950f3533de006800b0012194c3328e4f140104560d480eb0052009c08a8121145d33c62f0834e99d71d440f88db510f932e60d2819f07f532ce3948caf8e5e20541204cad87a2222a650c4150606326e3fb8e90991f38ec1a64a7b860629ea635c4fd1bd1313e1e48a2e988f18145274af1825204940ca81be9497293c4378e611496295a576c2570035292e3018a4a95cb13642698c4895c321bc0df819315aa192a56ec58f0c9d2b560cc81be959307cc70a4abb8fa61f440354ab787922ace0708358954f13fc2808c34887f10f421f806a953f229445186ff02f6355254ec42f086239cc035856911452a5672a8675114e228c21784310ad201aa546c1430c9d2a16507889494ef269c4a94a73939a1c5a537c86907f20ffc15b844a94930fe415b83fe9473101c51341c985a607241414a2d9be60ff41748ecc9453082437f49a3882a0e6c0f8897a930f115c1928e371871261674285b79386279228fc6b90a3e16da03cc5a700f226524c0c365130e1154479497b938a2524372894190be0d2a3e0c54b09b517de28f86e28bbb2b74008800f13e5144635e83291321140e0f58c4689eb1b4480c44d588361f0444a42578f6e1adc39b87f704ae22b426a871512d2381c4e68dcd004a15544e18ce113ce324c44a84f5105e059c15680571a0a1a9c4cb85170b4d13563fb8257115a1cdc35b87b709aa15f428889e713ca271467086e3112612cc2ee89810bee140a2eec55512f6177426d451587660dea288c7f704ae22b42be84d5006a22bc51481910e6e1adc3db84f5105e23cc46b8993130a144437189c71422224c2a986a70b4d14462be84b30aa2140c34685a684af1fdc39b86b70f6e287450d8a1f138a373467089e919261b8c65d8d1704ae224c44a84f510620ab40e28555059a059c62888ef1282247c1828c3903e913563fb87370d6e1edc26a88ad143a287c4e289e90a221b8a26ac4fd15a61fdc39b87b709aa145441744d5806a1fdc39b86b70f6e279c4f289e3138a33846608c930dc632ec4498895115e0ab426a8167145231444d14a298fee1cdc3db82d9059e345c512c9cb106126b636986d513d9268e2be89a1832230ca4c3c36505b20d9a4b1c237077609ca4adc0c306560d32485c8bf153923f62f685ef02f633c2478cf65191d23b635f8c4e906721b47a8482b8ea221f23c0c011002600e234ac6951a511dfe406872a8efb00a401685f28eb7133c2f546c789ce3842362cbcf0d262f02314cb130c522ea234ec31710ad1a6e635834c8d33071c15182848cdf3284504466d8f6e20ba31acbb70c0e2f1a315c963142918365e386111749178e25e84ea8baf1d3c2db45c591fa1a722dbc1f11c2d16764568dbf0fee2fc22c1c873195914ae6c885239a4a36fa28fc9c711f5146e5cf861d176113e60f8825c89eb024c048883489bb2e8c30e8bb488bf117c3ff88ae89a31f8c67544b78c222e8a205cbc7174a18445ff44098fe622ba1d5c7a50dc50de65418bce84fb21cc3b1888c84f70e943be425b8f7e225212bcd170f6e36a46494251855e2252000c0011f9509363058b3c84370e940d8848a83df186459d41b584423dca0c0c6c304361c5a08bc4bf00fb156c275407992f631440f78e8880ef2af42f8405b82560f82003c09f01f500162e386750bd9000619380071836000454c8a5515b62c940028be5081a016c45f8b8908a20e6c03b8baf00f222c467d88af1ac201f408b8a0f141228544a4895d11be3dfc1ef8487031a2bb40da411788a2295456d8079115e0e6c2068a991c06225432e87a312162a0c64c8bdb03ca1da408b4079873610341938a1d1436288c4a48ce112be237c7bf8e0307be121c32e866d030209ea03bc39b08a2174403b86a504b501de2e8839b08a22b6c52a88b119ee287450d8bdb1292338464c84dd135a07940f3862d0eb5016e0008007183600145f2840d164a2b6c54c8327118a2f8402d8077175e09344588cfb115e0944504895d07be063412b807884a31fcc5ef87f717ba1b443f7840d112a1e8c3db8bdb0f36404c7af407d881a0c9c1d0807d128a33444ae8a1507be380c0c6865d15c909365d7840d15b629541938a1d14362524670895f1c0622541ef83dd081e1974336866f0f461e9c3db8279179a23544778bdf17b6245449d86cb18961e7c29a815503ca0d4406385d90272264403a81cf839e1dfa03bc40d15b6295454c832700ee1a1c352827d070a0e841c48b0716b6093443a888d0c563ddc5df869b04a2283c50489c51292257466083df07ba22bc3ff87f3202630cc5ed893503e21edc4d085df0dc9094620683d91c06225432982510bda11bc06a80df029a35ea13ec0770d4a174412dc6c704af18b47bb411392920d3203bc5d1081a2b6c52a8a99064e22c450e8a1b129233844af8e03112a103c1ef83dd0f461ef43d387b702b619c447588ef00ae2f7c5ed88e7026a18cc482893b131e1b2c4c881cf050a232c03b86c117ba1d7c37f81e519320e8469c405b80b6044a126c699177d044e00080c585422efa02dc0071836000400288c508ba2d6c1dc887508be2f845f2840d164a2b6c54c832700b622ac35281131c06283c5088a09138a25246e689e912ba18ac4468f77177e24643168699129e03141268bdb03e21edc8158ddf06a1) (ReplayFast.packedGroup 6 0x19227f4c3030919130626088709fcb0d6c0568e4e90531e8c41488a9080212127f0c14b07f93f6e3d686e49faf130c2774fc78e8236927e2c14b0c9d3f0e2d284d7105e16dc3714fc1898613aa7dcc4c31c6d317e4d3895318bd3ede2dd8f8518913ed67588240816f02e405b8870859317241644fb38252049c056810a8e6321943984fa590ee21c27cec0e10bd93e6e26287989f2f11a47cb816b187d3e5e1d683589f2b0cd41998b51080e2d3a76ac7611da935f63a981f11afa2a0a7c9c42d1f230cd41fb4f8f8f4a1e1203ecc2f00f93e365a78e3916f13e2e1bf8a4306f93dfe0bc850f002e039a7bec2970f3d3d461ad835702ee3d427b5c33506ae3d7e214842b00d53d5619b86cf06b60d5c37f870102ee15a47a8c2c500d53c8e3aa8ba09e3f1d9c6654f0b90d20fe41ff817b056e01aa782c3c70792010a781c56b02f601aa2e0c5c120113bfe19a8ab29dfb10bc4524eed8c7a18dc0c5815b1f2d3ba645388a30862340267dc5f10df60d72560c765046a1caa168cac10022003c00989f6830f22bc67d818705a230ca76ac7650fd9277e01280230dd51f0e02b89df0f853b4e36f894098db30a46368d909d87036c071814e95bb171c56e8d7a9d6b0c941c383629d2306d41b18365044203cc5854a27962a2d145998b49166e289c59a41b5978606d45b74a958602314a004c00915292a760048a9c91e30024478443f801210fa3c0c0090f01134600484d09577002455d4e8b80123b4a73ac0091f392a7e0048a9e91fb002447e46ab80121aaa739c0091f3537060048dc09cdb00247b5408180120202735c0091ea92a4e0048a9280ff002403f4039801200e2041c009010500ee004803a807b002401e4e63801239ca3f4c0090fd139860048e8a9cbf002476a4e4f801239b26bcc0091af134060048d0099c700246714ccf8012333a62cc00918b132260048c8898b7002462d406b801201aa62ac00918a931060048c4098af002462b4e3b82f605bc1fd4e378ad213aa719c693115927ce4f98a050c1627aa717c55b0a7d29ae0048f1e94bf05b40a64a57856a0a62527c43702ea229a517c171095528060b7814e93e30e341928e7510f926fe1df8e2e934315d44d048999dfe27c2281c35906ba0f1c10744d993d6281430989be89a7105444c43b589b2134c28141ed843e093c38b4027876a11a4735400d83d60ca41a7400b87763bb2004ca5f001a002c0048027140100ae3088a04804f003400580091dfe293c015802714d500b60f68c988057003400580091dfe00b453540278056295c3078a2f077a009a68cc6d110323462716c19b0209381620881f306a5359e3298d8099ef100c1938a0c819310740648352989f090c1778e0480bf2004457402985ea1212013c05f0052009c5784c498d2622c2016c02b209622ec01649638ece258a52dc6491497165c3cc4187830a061c4584a4385da090a51dc8750772333251bc303082a3a42519c485112a188e670896e8c2b1fdc38d45b999c230e216cc2d90b71072e0e581c5069516e6166848489b70cc42dc89a6822b027c624402b8012002c0068d67146e28ec08a832d136228cc4fa86150c46290c52580290056115c52b835b06ba33dc2008897141e28544ff88df09b6121c53581b1189d28ce52580290056280e216835c822b188c5218a3b08ae045430acd67146e292c1c28f22822b359c51b86231486292c014800d00160024015811512aa25644b88a0309b629ac1ad835d079210044df84870362295a26dca4b005200ac6b38a3706b60034005800910fa136c51983c5137e1854502411594760034005800906ca04544b889ff1c6627c46b38a37149600a4006800b001200ac1ad8e2d145e0f144dc887d09b71d4426d8a5a9c5b28ec006800b001238b2719ca3b06ca359c51b8a4b00520034005800900560d6c1e489bf1c5b03cc502411594760d946b38a370c46290c525802900560d7420081149acf188c5218a3b08ae38b47198a2311be359a716ca4f14ae188c5218e2d147538ce3118a3b149e290c6a48a569c5b255450e8d489c2f0c0c6efc5a51069359e51d8d67145e0c943118a43070e017c014802706ca03ac6ef81209c2b10447f44d8f9b1e08a2708c41106960a9c2424ddf835206fc0cb81930c46290c51d8387149600340058009090e31342008dde9c0f0a541ff4e0585ce1e6a6efc3f9136136f6178847a9b73105422b8325070e28745118db59292255446f834b06c6092c6d4c41509091156192838708aa03dc1b247af88261eba626c387089e3132623c19502151df63b783d280c7225c2008d68805b017c016802900c617bc3be85c70d05297e00680090016311c4f548e390ca221a3a3c2410e65136e016802b0e6a1d1c52f40cb92f2238c02080cb09b5096e20d825a9aff1194078836499ef0034005800914ae33dc77e4d679ace295a6b8c5c70be135a634488b10c72113409583f89acf003400580091ad1188e6b3800d001600244f8800d0016002431189ea9acf0024005800d14ae359c6b4c60f1409359e5178029004e00241e78129024a06e40854cf7801a002c004866519ee171c5004d6186b6123c1ae4d55896a14a269cc95906cd297e6b38a5e8a3f1d3c28f4d35879e047a311c62314ad34ce3f886bf11b1347e3fe8d1e822b0454243415f8916)) (q (ReplayFast.packedGroup 6 0x1c3c3608114830f10544b88a0f143a36a42438c391b020aac0c38161148d43e62e685cf13793b462178ed087530eec446439987322bf41c98af887330ea41cc8b508fbf35e43ef90f7914a228c33e843e822b10541c38325115e287450d8a231292255467088df06c60d946c08c391c220d340e581650aae045287acda31d1a3fca46dc80111b6360a73ac8bb1ce943ce181821aa1e307ec1ab50ef914e228c3efc7df087d33b654186b719d943b63128b9887b7287450d89d713220f6c3c34293852600427dccfb9164143ae11e822f0eed43a61fe819d029d439e212842300d51796435870309ce1794872c8a921c710c4870c42f00d5437e45388a308621342695c86b1a5543762908c529f5b1cac7d6872ea1b711a41bd50d9829e01ac0ce842f1e070a2c1fb4e1d9c3a3c0a782ce1d1e093c2e70e8f0a9ea338747a84f6b9c3a3daa774ce1d1dd13d5670e8f54801338740044a9d9c3a2a72478ce1d11e110fe70e843e89a338742684abb9c3a2aea745ce1d1d1539d670e8e74953f387454f48fd9c3a23f2355ce1d0d55395670e8e549cdb38747364e6b9c3a39aa008ce1d0021003e70e800e802738740094e639c3a398a3f4ce1d0fd1398670e8e609cbf387472f4e519c3a39426bcce1d1af1340670e8d0099c738746714ccf9c3a333a62cce1d18b1322670e8c888087387402140459c3a0112035ce1d00d5315670e8c54988338746204c579c3a315a500c3fd07ee06745004d339c3a34cc0078013002200f439650d79c3a19dc339806aa1ab03840b98175156621bc2f64c7981c231e27edc6b91fb5434e1ce895aa1a3387421f88a505860d723c1ce1d00261e0a867c8cd18a20ca470a50cd90d615a42b585f0945338741048a290e0215a47a84f6d88ae2e427afcb5b04422f7276bce1d1ebd31e670e8ab306b623c4160817b088d259616282c306bd1c6670e8c410f3515fe70e80131ed9120670e887706fe1cbc63c872a83db08241ad418f834a3b5a0b1c38904421cf435b81f10dce27044e48c95188a24c466890390e320d8c1b381ed04b20d2c1a7857f031e0aa4240816311e62592865c2ef0481432645a8dcf2071431e339864ea18b115c45a50c38f3e1e641758298a1833874008800f002626c285fc7990f3a1b6485ec2e9053139ce70e88bb1ce53b964398ee49d6f274450f8eb6a177182c5a050b984421d2438c4eef879a3bba604c86d10d6068c60450b790e61d9c39550b5802e0412843c19b210d42ce3d38b46a1631d7439550af82860ff248dc923123542b6110822303e915662c28558a1571174196836a81fb03f403f50a9912635346a250a784ae2d22852c1ad1ecd428e13c8786a14338646a68ff2a13f269c50d88b6a13b37ac724509b90022d1a4b4c80112d142667f990979a9a1d5a84ac80120453cde35c8f36a12713f43d68968a1232cd41968b328a8315742a04d9b870e366a847cb7503e22c62788cf11162d42361c3839b162d422e59b8b35080e289a844cb7b0f6e2dd2843c0b50299421659b8b3315ee2cd4841c391089e0eda722c73b0e6e2e923c0ce1d001e1e026f4c6b71c8902960528baf0cba2f32562cac51bd14206119837aa0ff05dc225500387760ffc0ec82429f8738740088013001e27d279cc7a30f323c5263cc1a118f137061778d339c3a3702564c3471f7120763a18d3290371dec79c47b18f622b22398ce1d02d601aa396c7310e59024e40d8089103901e604980789f7309240004aa78e9a3f0a1dac023076900d601a8aa699d70d1c0004987870e261a1d1c3a319d506ce04781b29df7130c77d4f8f94ba400a7bec6b91f1d33de1cd8cf69c2b0e6c70a46c78fb61b1a7a9c5971ea535ae2e48d6a98d71d046354ac1902a2b024d0c09313411f0636c8f7c854b12d43e041cf854a073a608c6cd182113b62c684ec8de71bcc7dc4a5783a6295a4d6c6d1135941f670e8011001e004c4de507b9c3a0044007801313f138b605a8e2c9a1b38746864dc18022370283cc427114d41de22e8f729c9f00541018e4ea0eb10546f2c3871bc941ce1a08870a0e322ec451506f807e0e9412f506d8a121cba6fac5a50e821fc46fa8c6aa0d7005407250698666393c7f280151f15419e3b48ca69b1b1d646c6470d8e1a36b2832c40d191d418e2038a7aa0c3105422b810f1a89417e3478d28a0bb03841e2835a985b1424616505b9126416632985eaa0af103444a408d8a12023282ac4571d69414e0ed82409a7334e44e94ed98ebe3b627dfc8bf1f7d41460e9820ea09f10b4454504d852e1e6a542c41513462a12183c22f06f50b3e243848d059e0c1a824c32506cd411e2f985ed0b9213aa770c3251dc141167c08d0301c9410e00b80e4a083373c45a503f9bde22ba492c925045540f6348903b88b622c281cc6b70e2d40ce10a81e2a05f0ccc28a5029876609f2415c7ad0d723654372840103ca0d5a1d3c3a71055409e3dd88e6a047115c35b873d044233fc38b50218fe6329474249cf8442273a80fc6591a9e40763448d4489db1314276501b8f92228a80cc41520270c941a64efb89ca3bea808c8210f35403e00a814ca01736e46a25009877a223254ac2fb15291efe3df830110613ff63af88889ff7327423d4ff98b9a21c2630c5cf18c13fd6101835c9fe7101c44a45758aea16044174fef8a7a) (q (ReplayFast.packedGroup 6 0x3bcc2e38087011211f43679143067a005456e8871029a21d4032829d06ed46260008b6b16de2ddc5bc8b7316f613f475b8cc68a5b2d1459e8b4116923adc296518780022dfa8c2c00116f9450e19e8fa4a25b021c20580e9003200542758067029a2b7269bc3271a6d14b65a28b3d168e31ac59c40e9803214b40744f5f8d7e1c5a248cf5f164903a68a586f90d9e102c04480870032005423e8479067a301c0aa83b900ce01a40a6864d0b2e1e6414e81e306ea41c4033876d006e0054248835701d20494727c0011e5133163098afa95e710d43b5c3ad06ad1c965b785b316d912468968491024e393a391c6e31126450c5d8440b81120d042058af315ba171c1f987230d9e1be43b5875d0e491c8e57985c70816006422684cf0e6a1c8c3b184eb00d2156c2b087c10c921a1c66281e522ff45fc373d153138a37343738ab0998b171c32487630b2e1a1c3e0876f15ba0f9c454834107b2113439a8cc5230711a42b2918182c645ec8bfca1d116145ee4e28dcd0e4e2ac2662c76322a61dbc044844d0e6a0c6c42b888506ae22c450e89c51b9a2ac43938ba917962ff46628bf68e4f454c3934ab197d22f045f38b9f09fa331a393c6e710362d1c0f88b2a8e472bcc56e83e71152102c22684cf0e6a2ac42c787c10e461d9460f91788e472bcc56e83e711522ac42c787c10e6a102c2c485970d0e0d04226872308d245fc4588a1d13fe1c9c0f2917b1d0e2acc7bccf7910f93cde5fd8bed1e6e300a393c5c70eea1b54393517f892e125442b47239152022400c872300d213aa8bec3c1156545ee5fd8bed18062f245f18fdb1a4a344a558cab115e545e65fd8bed17ea300c02f8d25103545d6457915997d220045f34af3881600646038769008d1c8e18d88c310ad0dde43881e306ee21e2205c3410112102c3918add0b8e0fcc8758af30d9e1be43b6915910e12bce1a0840b0e46171c8758add07ce22a42678af30d0e163c3e09174a2ef088446d51758e6a45ce8b89160a1e30f1c8785161975245846005171a2a63c544b4859d143a27146e686e317d245be5e08be718d62e7a8a6c3c706ad25a678a8bf317f22fac5e3915b12d12bce3918ab18b8e00648a6864882c72fbc5588af317ee2cc45b38b4d064a058a8b6d16522d245ae5e5868d17c945a68b38257228b45145e0516797ba1a345e15165978e1a345f050eb8daa31fa391c40b003200548a586f90eda13a4391803700ce43ac2d6904f11462b540748885025244f28b1cd830e362e8c27e8bc4a1e72e345ee8bc316522fc45858daf1f9a43ca875c76d006e0054875913ca2c32f2c5fe8be517ee3adc635515f97e6236c5fc515d97522f2c3098b129e9f3d3c586515b97e613f45d2515990ea455e12281e2a2ab2fa446d8be6a2a7395c5f486bf17cd43ae044808721d611ec78c8565079e03a409250eb88d223147d3472583c609141bb887088170d04043840b0d9e1be46038add0b8e139c1f983e7028621c40f1806b0e4a43ac89982c706261dda8a8cbcb177618245894727868221c4327872507e6078a391c6f90d9e0d0400c84e90e4e156c3e0864d01260fcc39181e28a5b14b4274440b8032102c8a6c52d09d5102e8a58add07ce22a41f98341089a133c3e0840a8ee33494371440b8e6a1dc43bc86d50462078c0f28a53081645444e08cc1183e45328a8cf151b221bac5f48b9f17b6453e3f98df6a29b10245fd514b8032011a8a4c8a91146109c463514784ae2f728a2c68d17b5450e3328bdaa28330046018bfd0a562fba89fcbb1176a2edc2958bb89b232f245e08bc71b222f1289ed13d227e2c043078baea27f180c3048b06a27b2efc5d5861b160531b65a98b6316c22d7c7378b5a8e4f1be43678341003213a42ad85610c9a16641f9850d0e4e078a3c1cb4b16662d245a38b43182a31b2015c08300561e0a154c831105e225444985a102ce0aa4338513b828605dc1fe4c6798ce0d8a576caed137544e603585351cd544de19a879b0f96397c857ced7215d44d60d0819b07fd44ce176847aa263066c05a810aa25f2fdc32e8bd0a25b019c0348448a25707c41cd825c9fdf17347f74803843e200c38b4ac58d7e2b12501c335140544a62e38add1ca6193a893c6750b8e1aac45187cf09a205b40bb8add0c9e394c2f8512580d610d487d5123899e4162890c86d06b5447e102835ea14b4294245511d8d921d84395511b8daa1b4c4fb5119867e0cf44f949858bae1e944c2418f833e0cec1ff818f056e0a6a88bc03b070518ae20690570c560f7a21dc8a70876134288ac4c30bd518862f78f0901c91876310861d15fd444e23483f8a2230c5c7ac84aaa21f0b8c42b510d8a3a18da885c85910a20afc18d491d923a23aa884c7e910a9441e29e90c2a147428c1fb4a058026003c0088a04a20b194c6cc5103925e0f7c3298254863f09d413982bb063d440615d8098a1ff161c28442a384060d6a114c20b1ea21c0a0e2c1c505a60a8c1144d0f9a1e1aca7c4c64f1f12192287ec56b117643f425584a702ea0f3c03582b91d320fea87ec56b057e01ac0b78e3b07f20b7c1a080990f920a6a87dc0dd06b1291e11b887706fd21364268845058d10d621a843300d51c3e387864a9237171c6bd870f8c92050c29a806a8497105416c84850696384412582298452246c0fb411588ae) (ReplayFast.packedGroup 6 0xe7e163806a823328f423c80891ca6025478a838101d21be42268735023221d443b83710c9e04ac14e91b70eca0e7c69243b198162e0a08cd1410d0e28f423c82ed070203a437c844d0e6a04643b4875f0eda174c8c383b11fca22c47dc8a1d0c0a17e46e68ba1198e2e8a7f2c8b1143a288c4cf88df1f7216cc3028fe517022dac59c8c1d16393ee67dc8b6e8ba732741d9833301d60d5c2008fdd076222c450e8a1b133e338444b88950ba63f943d38ba30c0a2f127f2cbc722b618021d8cbb516da2e0c8968bb6823345043438a3d08f20bb4178808901d21bbc226873502323d6c3998d25116228744ff887d073f39f4605839f170504668a08a3d08f20b8c17682f101120e0407486f90dde113439a83331eb61ccc7f283b1236e0dfc08c826d17921a1c6058b6d1706401c58f4fe58dde28f423c82f105da02247ad873307021be422687351fca376e1c28ddaa2ff035c05f4ddb8d0e376c5e44fe586663f941bf5141947a11e40448e53012a3c543244bc997f62e9c5e48bf500be13f4561cdcf198d2a065c28b81171a31ac5c84a3d810e394c57947659a4a21f44fe89fb13fe257c66088af0eca426c6938a3d15022b0c0c38b7e9a4f0c9c20183de9a4b2ee45be8bfb17922fd45a583270b66348635f8f8500bd1d965c7805f171902ee438864b0c9202ec8dc40e9812a03a42e391a3234e44a40a583e702860fc445491b90c921d94235846918361de634384cf0e6a1a8c53585970b26162427084c300d61d1c8d8869d22e51d9607485c7234e0254894814b2372192434383e711520fc40a183f307b2468c22684cf237611ec6de913305c6020425e84e1098601ac163876514c61de43b9820522811de60f287350ede454c4588d21231d1d960f286870e6a45fc3b28779040a1e0c3738d268ecb1a1c39a876503ca349410851bb8b8e306c43a8871098629aa8dcce53097e020a8dbc33306b546d65cf8be9164e2f6c6c68beaa36727146e686e3156145e62e39178a137426c5a251af917e412a8d3c0e92346452e2e3914b225146765d18bdf0c4a2c328c8cb7517162c9c5ed8b09230746743ab51798c9a452e14e85eca27f1ccc7adc4bd0a113cde5fe8e2990022fda610cb9f1782184c5844c15878a0d62391c561063903a68bc844501d2011c2e691908757084416340e9875645e42228af301d2025422684cf0e6a301c6108c150d0e38a402380130986165c39187478ece21cc3a34e29980e0cec43a80470b9a469a6c8c8751c51308604a91790756301c1ec844515e6452c22684cf0e6a1dbc3b1804709e2173400984c300d2193c3248597041e0fc434391b110ae460c18d4c15888a46bc32448c3844223b21d5d17907b2111404a844d05e20bb423582e308e23c54327864902960f9c1f8808111520eaa373c6e716ca0e1c5c946e7982a30821d5c4c3229603a426786870e6a230c1d58a630e6a1dcc8a088b1229a28740f286e6875744fc1d588b1143a27146c886071eb5230e42b91b11185349e69388b1143a27fc43e8f36a36321fc4385179888a2bcc8bc84450c9e46be2e68046a35b17342e78082a35718645b94cc98026003c66484eea353004c02343ab916228744e28d910c0e2fb45fd83ab17fd0a76057829ca34f130c43851a5865a16cc40e4f158b9a173c0404723a2a622c450e8a1b138a33848cd8f150e45466e5f78bfd075630028cccf15112946065dd8607179545e602384f1002e33228a5c56109e1102e17182f1086a124c2b0885681d312f4023409581d2102c8d1801123321bac8a580948dd71b3c37c9196812b4664074840b2346004489483e71152171c72986490d0e0d041ec847108d60b8c178844d099e1bac87580952283454c39a91810ede45045f78bfd180222c43d28770a2833c544588a1d1436271467086e3112a3ce65c58415168502568758019012a1dd487887728eeb215c2b084ea812b221443f80948dd74664205912907ce22a42e380e91ca6192434391a3002211c4235844d099e1cd4375917923363ce477f83c50ee93ce639a8f389c3f0e4c70f4f39899e45e434388b1143a30644ff8c1510f91bae8cc80e90816468c00886d5232e44a41f388a90b8e394c324868708e211ac1788019089a133c2758069234a079439a877903f6450445887831e72287450d89c519c21bac61c8b8aa34b079434385c7089a1cd43b282151a4b17b40708a531a4a466e65183989a4b2fb45fd88b11a4a3f6a8ccc0e90816468c00882e905e24664367879b2335468e0d2819d1af546668a59198a3430c0c5c5519f918a222a8cdc5c7002a466a8cecfcd04f5466e2f6829d22514666042840b003200542758067029a44a28c9cf1523262fba8a5c6d92311102e07480190816452c36786f9232e00440a481a50c9a394c29a84e8a32f0d0417691958522078a8c9cbfd0f4a30021ccc39910f9464645483e70c9d463e5938be717d22d7402f918d9b9e38e2205c0e90815462e45888af22ca1fdc8b3518985e20ba43cd5143916228744ff8f799ef24612896c7a72131102e00c804709d21b3c37c80670ab6102c579c1a5033a1932205c015002234340a682e90c9e21bc0f1429d82d60532074c0870816022423e833d08f203a42e3912d0d9e1be42738af322860a742c785970f32306c1bbc7350ed21db48c4429d8b8e)))) (q (q (ReplayFast.packedGroup 6 0x159c07486ef0df204648c4807d18361db40aa85c70bd2435c1cf838108fa35846edc0010eef2dcc5b5860b16dd0e7e2e3876d0ed2462443a839f1c5621c47788777067e376c4d8407d803201f47a981a50025405e2cb86a29ac3301c4348d60a00f2dcc6d68b6e9faf422c5a6407d8b9a01f2603c8711e420ce403f407d802e14f403e411981d21bbc01581190c7e306c3af81a50d46301c43a8e2b06ed3a363128b00823300ac08c80170b9a12fc03e4e71969238345a3450f8c0a2ce21b9c17902f60d7208cc0e90df200ac2b386530e6a143c2f486751fae306c3af876d02320e041b9837682331be408c876d0ebe00045bc8b7f16e62ddc5bd8b6b1d1a383208cc1191ce1301e0438c069fcb0ebc8db4fd781d21da460d4e8d9d1a39ba7e2cbfd17522f2c5fb8c6b1801143e287802a86e711346b08373066e290a7c6c1e301013de65b68ceb1675376e67580f886e70ce46b040e980560dcc6ed81a50c8203a46648c2f1ee3165c009439f810e02147b8833d0db240c41cf88709de30a3400886d91de13dc60d0819d00fe0cfc05f4ef3881a101c59b4733817e01fa23ccb75125e2e2a1b9c02b0ace178c39a84450b8e19d486b8ddb0d0e069460d86a3011216242cb847908fa1a7443a84cf1f8221c41b9873322e53ace21a835e9d370bc48874e71870237864628d089bb700ac2b384450b8e045c6ed84ea817700045bc8b7516fe1eb405d4ddb802e01f26ebc0bb22c11a7645f869c999300ac2b384ea980f022423e4777867a0cfc0414095a326025203ec07d0ca11c7e043819d1ca61942222c02b0ace13c205dd1531126283c50489c519821b8c8ba409593863384449919a80fb05bc0ce814c8057025405d807d088a1bbc37c9189005613948d1871f10f2020c351471f8b8e4624630891b1af6020c14783e707e21e6c1638d3f10820e7e38f882080570e7c0d2807d01761114377918910f202543b28c070b2e004c4f5877700550e7e05d807d0eca0e7a651ced706b91116222807d1946332405d80950e6a468c43c86870b8e113408b8c070c9e1fbc2cb83f300261e7c4f586b50da241f445b8a1d1b9a35045024cc980fa02ec1788117180d328e4df844489df0e4c43e444580fa02ec04a844515e61c941cf84ef180e165c8d44c078f321e7443583f30c9d13be1788c2f01010e7e324864d10d60fcc3cf407d80fa0e7c2728095234602ec37791890df2139c2778f53001e27ac860847908fa046407c802b147b1db4675402b801e00aa277c5c7231211346bd864909de04ac0a6853b136201940b690bd11521e6c4fa87ef08f211f408c80f9202e34da3bbc7691bad0e7e05d807d0dde462404a8777034a3d4c009839e8eef02ec03e86ef012a3fbc1cf44ef8b9e3bcc00744e3833a01fc2e7864a873f1d941cf84e880fb1ddc04a80bb09c6468c4df84ef002e003c2cb807c89df025405d84e32346171c08b864f029a019c0328fc1218501f603e84ef09d526fe2e381170c911dde05d82f100fa03a2271c44515e603a427191ad0c923d4c2cb8fd709df01a485f44e3888a3324009864f09de21ac1cfc069218503a61788f71217d02ee04a80e90df228f405d839f137e228c45483e7085e10c41f18427225201ac2ad84e30e4a193c01d803910ce11ec1bf88850eed26fe04a80e90df202ec1cf8a3d0dde113439a89bf09ca171c894814b07e227ac438802b0ed21d7c3b68875148526fe04a80e90df202ec1cf8a3d0dde113439a8c070ed21d7c3b680370eca1c944df847b0aca290c2e688990c9e3c641f88eb310e2220c092913c948727dc4f6801b137226f44618a259b9e017a4dfca43067611a443a88710b9a46b487c89f913ea27b400d89b9007220043d38c9d146e03e2478c3030fe21e9c512489998c246e4324439f81120ba41718f151ca61c94327808107ce050c271839e90f3003c2c787248eef1d9444c87258b9e3f12125c1cb049502ee51e914b0175102e21a83bf8672378208cc333075a23c41ab40bb823228f407486f9012a39c423e80891e2a394c05d87690ebe1db41df88690816193a1dfc3bf147a11f40448e531e2a0f0c7f284931a0518ae5fe8b6717ee38e4598440b853a35841dfc40b077e2cf2205ce5b19d62de43928b4f16ee2c6440e8b7a877f2d2459a8b33168e2cec58a91a51689034e193862a817728f4738847d0112394c04a8f15023203a437c844d0e6a02ec43486490c9e1a1c14e8d6119463de43b08878817739c40748095089a1cd405d868701a60efc5e488b1143a27fc43e8c1918163a6a1dfc6870e6a1d848a140d3812a03a408c8e71017628f423e80891ca60bb41788f8d08163c5417182ed0df21ddc1df89bf1fca011421a84e301020ce40698d60881728f4738847d0112394c04a8f15023203a437c844d0e6a102c6ed8fe586be0a743274f8d8dde44fa05dca3d08fa3c5437780ba9ef72ddc7c68b189ce339c443a8c069ce3046407486f9180e1d7c3b6837707720ccc1ab906909263e9a692c3210b311d962ad84bf09d106d65ab81b516410dc65f08bdd17be2d6c4618b24823328f407486f90dde02541c0847901123c5472981191152193c0b6829d029a005c19f887106e246dc0028e7109d1174e7bd887c823328f423c80951e2a0b8c17480e90df2046427284e7010217b406d80d90886) (q (ReplayFast.packedGroup 6 0x288c4aa88df1c1a42ac6cd8eb3201938367068b629d6708846cd8b1a9c1b2c5c60e8b509363456c5e3440b98361db43af87690df21bbc39a8fd909ce102c2f489b11d6618526ffcdff1c1918567dc800116d62c645b98b7716f62d3c27e8eb704421852759c5c70eda0cfa4d8d1fb13620f0c75949b18ca6231468489b11cd139e622b8e789cd345843758f8d1436338473449b18b8e26c28fdc86911060d6a205cc1b0eda102c6ed51f9962a3754599514b8b8e42448948e53010e0a7219fc875067d102e7ec84e718361be48a583c3081610d41af835701c20cdc26c514b9fb2171c60d875f0ed21bbc8fc91c90b8e2cbc8a551f998361bbc37c87690ebe3f648fc84e70eda47ec7298087229547ee2e3853b136221a444185ed06ae038c84284471af60adc793879a93633c1c79089b0a3f3171c43a8e2a8c9b193408251f78ebe0dda8facbe716522e345418b44a3e70ccc1d991b710e2075c54551f1974a2f843058bc6a3df2e8c4618b1ca3db2e342278b5e936326e44d8801b13ee27e44de8a3913e946a68d48bf6a3d70d741ab83c901cd425e84b892ea3d324bc6a68e18a3cf2dfc5fb8c01172a1fdc70c4e678442399a8f2c8971de62cd46c08b68a3c73bcc8e28b349cd3225c4498e690f4e2dec4978b90a3c313bc1d851df90ee446443851dd8eae2ba44564dd78c56373c6eb51db96f22ff45ef8b8f165609ec58651d996d611445c04619976618645ee51d79162290e52188012399401e82b8b449e7f3cfc8038b78a3ab2dec6758b48a3a72de46758b46816b02d401c50b3a1662d228e8c867165d473e5bf8b730cca2db28e6cb7708a22e32326c1a30c99472e5ad868d16ad46966d68b728c9b066c32650c1a34a22b2803cdbf16f53e368608e19200d296e29d8a5a861b0c34163429385263e32525c53b14952ba65748b90a10b421414e43af86660ebc1ab433f867e21c28e4c7991e4e192219fc33d067e26c467589e09f1b1e6c6e08f8d10412c465ee8d411739207640e8af4855720d4155882e8c3b187458843e1971a3fa459442d587c20f7c16a8284a38f04f403551c5882a2da28e1ccb1146933a60b68ce8a38313f485c51bf96de2d5c5c2844f036928be0bb8a2e923b24740fa51bd906246868d08b268d371a6c43e51bb815a00e2295cb5d16c22d942958b62a35319945ee51a78f320bac3cf51a595da1fdc5b18f2b16f52bb65bb8f2b16bd0a260078fc320fa0044576422d8512020411681e2a10b02144109084a34702144105175828e01fa8b9c7b720ad451e1028356a287095c5c847838dce1e0a8a0d057168139c65ed914717c126fe4df91291ce217b289fcb6908ae2d3a896c6d9051a1e7a887d0910bd9421609e8147210a01aa860cb851b5a2e22848c6491ce2193a842d03100fd396e72d9090a0d32f145ef8a431a253dc622e8b549def44a40028e71833e0a72588cbe31622186c5dc4e0b96fe11745b34c4782522a3c62381249baf2dfc5fb8bfd16ce200461e4d35822e13ac2b3864899932dfc2288b9494872de42288b8e888b07c45a64155801e0532074c44f171501f623c88971c9239a2030d085168100ae39a802b0ace01f460d80610b9a12fc2618f710e3e03a437c84e50ed21d7c3b68d9102aa0194222847b0b5a1a124dacba5178e21363098b0e8ef31bac4578dcf0ef11bae37587f70fe62fc23bcc8af143e27a441a8bf3174a2f1c6f38bf88dd72fcc4008bf8888b11ac4278ed7085e3bda0aac0370b9a005c329844d18b201ac0a1817902ea194465186871162287450d8dcd19c20dc43158e711b02260c0858d35227903a603e80611ee2173438f84c3097a12fc00c8c1b0056194c22684cf0e6a111433a80e9232605540098dd71b2221cc3a388710b2e43020aad193089a1cd417882ed14c6375a074c07d183601842e684c3005611146c890d70bd23dc438f80190ede055423d842301d23bc4108847d87860d62074c02b088a435c03e8c1b00c217342618d911ee21c7c25f84bd02aa11ec18b86750cee006400b80e90ef221320aac76f05c641a48d88ef101d1018660d807d0056159c606806119921bbc37c875f02aa11f486b40618056159c60d8c0d00fa113439a8cc90dde1be43af876d02aa171c2f4867521ae1c7c6518d910dd611ec211910f136a19148b0852d07fa0a2c8c58a43143a287c05f89551b9a27a4075837118da0c941b2838900c126d62e38735089a1d7c3b686751b22443c43888832362435c23d84230642194c28691610a5a382c343864307fa0a2c1598a43095e02fc0d480eb2316327c50e8a09136a278c4aa8dcd18da0dc419286b306d63f8c7ef82211c1a2cb2705c0930b32382c0088a42a21f0d0c1a08a428dd701f401585670dd6332287cc87510e143061f886509de30cd47784c0d8ed213aa427c2e905c60b1a30ec61d181921362e6865107e60f9c163884f10993dc626184bf0b9a1e7c8c48c2f07e619440d28f70a17f1b8c4e389c3142227944188c011c922fe285ecb5d071a2d0a74dc28f0f3d213642682c71d3621042cc8012a1172f143468bde8e3f069438f46eb8112021437586a31c160202834c0890e463a6a778c34104211cce43686d90e6535865e58b4d16ce3b845894ca3866a328a23ed189051e0e7e3cd879f023314ec41040e987de0f8c163407d8056) (ReplayFast.packedGroup 6 0x287445680f907da0aa2638c06b117e439c18b90451106129a537cbfd17522fdc5e58cc9100241046f349f5915a200407c40e981d22dd24f0d1d7115926f63d286b90fe62a9a4dccb3708ae2cca4d8cb3b03e22c7a43fc8a909c243823baced707ed1d9645880f91b7e3d62186c287061916265b2845717250fb684d880117ee10545c642a9986238a2131c28704c60b1a0f0c5890b2e215a07ccb8f1a8a2d82045cdcd1a81011e2e68b2f14b6469c009401d98363fa420580f901160074324864b113221e46388e5307da43ac16080891a6a1bbc3b681e0803b022c07c8c1b1fd2102c3438dc90e4a193c1f5801d114621fc45c91b1008e1ad453590eb0e6a133c14982a90e1d1c9e5e08beb15623adc5ed470f97ba0bce5e182d18c162e82154c6eb115a28744e28dcd1562331c79887a513610a4e5f88ba3178a2f7c5fc86eb03af3adc6a040478dde21c200ec40b1fd2306c04580f91b92193c1f58401003a43ac1f68b2f0d0e133c39a804703ae0a468a986eb115a287450d89c519c246648cd41d78dde1be43af876d03c2022435140e5a2be1bac2ce8fc51cf1011e07c802b0816075c7f48c1b0116100400e8dc90c9e0fb41f58143165e1c9434383d9099e1cd43b4876f0ec6303402380690ac2112c10a88bf01ca02242cb8775093a078443281dd1f020dec0b1917b141e287444a88ad22b21eb48ce41e19b22455a072c8bf1eae21947c080e50bd900766e4868705a20072045c0f918363fa420581d7005622a4045889910f20d04781408b9b92193c0a18b2f099e1cd4387801d06823ac41fb828b0522078400885930b2e298c4b4806b09ce3f6200ecdc90e4a1a1c26787350c5a27b400e808b13ea006c3f987a705260a24799876705e6271c4e189eb1372174450889e51b1a0aa2149c7250e6a1bbc3af876d05251c3e6e4868707b2133c39a87690ede1d8c02382d106820fdc0f08d9102c617b4060870f16522d145f3872716be07c44e483250712334a387c70f16862ce45a38b3d2136424a387d17b0e1e28747508b2a8e1f454c8bd8a1d115a456440081f117462d845e284fd192d0b463b1876f0ed21c9439a86db13da0a4e4de89b91b2245dc4fb40f998363fa420589e101f23184324864b0e1e0b44638814907da0b042ad8c0d0a76102c3b286d922b60a4a3b2c55b181a14ec040917d0f361bbc69e40f993c2102c015907b01f210c4217806b0ab61c9453540f98056102c83d80f913c200ac205907b1fd21d945378725201634f6368828894df045c3b2c02b081641ec60d8fe903ae1bbc3af8a5b20161d94808855b0c8e0ffc69f90e7051e29bc0bb88fc81f3278460d8fe908161da408b80470c9e0fb43ce883f001203e24f0cc1b1fd2102c0158e9f13c222a469e8c610c921c3c0408083051e34c48bec8210ebe045a69ec9e10056102c74f8c1b1fd234f408b87250c9e0a2443986d11c87390c3cf4d3d93c200ac2058e9f18363fa4377875f14b6472432383f9068601fc35149e18056102c74f88a901f3306c3b4840b022e1c944dd876f13721d8c4de84cf03ae27840f88709139224c44e08cc10106020401c803b1fd234d43438b2f181a01a4033802b0e6a34f4456886510da1fbc1c189f701f208841c488bf04b20bd43ba507b8f82191c26c4e3190da191c7184d3d9a7a44e274fc3411d3d40461a183e901024042816d02d00d5402e32783ed0f3d13661a084d88e4f2fdc3938be69f871bac45644b7896e2f1243cc6490c96156c0a1806a8aff2d8422b8b8e85a33fa4205870f085e22a207cc68710f203e41688fc30afe402c83d51719b7e1fcc756515b8daa40c411d8010a1e70a2c0f150ab8dd637aa806cbf31d4e43ca7f4c5c71fb10bce3af804684c7098c1794445888a2cc27accf6d16c53a9e5c6845716bd3a7620a8ec08c9b2fe45c78fe91655136614b83fe83af102c01583351fb2075c2b385e921ae3b5c7538ca283af102c7ec85c721560cd42f68f9d01b6075c87584d883af3f642e385ed01b6102c855915b1a6a29ac85584cf08163f6482785c722b63e7401585ed1a6a1a1c08b87c1201a1dbc0718f5909d601a459780db066a1cd432686a319de02242cb8e9d03c2075c1fb8565080245a48ce8c3116622fdc8bb8b66a2d32d745c58457231d3a763b7833510e246c444187751d3a0c6a806d1530e6a464c375900d1159456e19a86ef0df2139c43888831ed5443e19a842122f942ae7ec85c71f3a3a1a618cc311035137626e8bfa9eaf00448188f5705c2215a842cbc316422e145e2909516ad41c66e688ec9f8b287450d8dcd19c23f146c18ec117e539e65c78ba317e22f145b084fd1cf140c68ca801097932d945c9845717913c963cc91a7104138360448f2495c338347c690691e6a20048b3440b95c2102c08b84eb0ace3dea4b4d16112d245a48b8500d8ee230827bdc5c7221d0a26040808300fe0a22759c869110647ec16083589c1b375c50e8a23138a373446f8f7b23b6206c513423f847e0dea6cdd1bb1f152b862058046944f2d7422e918e8817306c36e86ef0ed21d7c3b6803708163f642e38675224e22a427391b120e22214200843f064617b48a581770162296c0358ae113e603948428127067a40c432580eb144e1fbc3438d9b16322ddc5b48b4f0442431422b8dd11d69366e7a08e81143a))) (q (ReplayFast.packedGroup 6 0x171c0718822935724444d54f0b83b2313a781c40d064e0f72778cb291d332cac58e88011bce2c8204ac6f5012939e68738c9e9c9f22c44568f590fee3a9a721ccc323c230626c6c6eb115d34f621182b907ed33262e385ea993f0cec8894c0da1ae35ea5bcc3251672470458a4ae1885e316256ac47308e20042531c44d1491297e0d286a29497330464f916700be422a521c3431fc127b62e689bf8a7a13343cc85951e4921066a788ae9047435c2f847758b9a192c32481430a6201aa391c6530a3a1922342c14b18c229241fc865121ae05ec2ae86848ddf33847604263947e098c10643c18782449234ec41b112d19163398ca28bc7292486b44f18582435a23cc53700250aa65928bdf1c722d6a148cdf307fa0ba414d426385820fea015c6cd0d9e00e200ec09518361d9c01b801d0ace13c433b85c70ebe045c13186510522421c2f484eb002e05340c98121010a021c7e080190bc619d486b87630ca600ac1548c2f18961fbc15b82b314de2b548b2916b1f1a286c67088930f6e11e2154c7630ece1d7c40f8a5e8523025460d8873003a159c27885c70ebe3f04438811704c6194427580190cea435c2f485e30ece1d8c329802b099e1cd47218d9114c60aa477883eb07ea464c3a382c70fde0bd4148889317fa2fbc35c90be8523283c50889c513d20a448da440b8b9a004c0a48650861b2c845e18bc516ae08847af41d7975e16945cb4095812a3f620b1cb1f04422d52072cb471b022e3a05dc20506b50256131801d01ca02ec33a86770b8e194c267873502c6102c00b84bf098619440a680871e4a02520b1c01d01ca02ec33a86530056133c39a8163012b454c04a8a1b22da3f0a0b1d0d716f20a3c62540e59836007405d867521ae17a433b85c704c6159c329802b0e6a1bbc37c876d09ca00dc190840b1496364404989bf029619140a4850d22c244c40b1859901020c341438341206206fc1fb82170242100480680e5112e1bac8b28a0f20e239e20b1c0930a1a1664008907d0bba2814375801b13d627b435f81d68177306c131801d0ace1da460680170ede00dc7e081170cea435c2f486770b8e194c01584cf0e6a19444208163210e0534043808503261c8c41181210d3a2b8467780bb148636320b1c3d91b2233240b182a999460cd415a877482c745a4842816322f60aa4507868d1c922f7a664c8bf062e439c25584a7079e3a62420cc1b0ed2045c2e382630ca200742b3876f006e3f04606867521ae17a433b865300561cd46178c4b234e3a6c78e87ef101e210415b82b50026421c0c98a6f02423634684835d06be0e146648be517961a3469e4cc9864636346648f951f1a287450d89551b9a46fc6698e4f19c238a423c4e4f96523a9c7484e298d6e3502664ccc9112d36368c391e5199335347c64b798cea435c525886d0db229240a5828894973a6c14786450a760784524901107f527863d68b8a937f19440f08a49068646e2278c75f09e118fe5968bf316c608848af43eda1ce0fea131c01d04c60a7e33a8fd884c700742b389bf09e2383400e8567137e178c14f8c1b0c7e1cd42f490d707da006426189e110e61d9c5258a810e8e098c8f98b789497007486b83ed183627843b38037098617a44df829f0d0e194c0158c2f1896292c3f7828f056e0acc35181a3033204845378ad59f1a286c6708cc91fa2464444990890f6e425c5c84a6f8956221425249e1803a435c4df829f0d0e194c39a8f2713c2454c8b082930dd642743938be687db0074321802b07d9278600e8641185e1e74147840a937f3f6400e86430056139486b83ed937e102a14fc01d18361da42b384f10cea435c2f48677181a006400b876f006e3f043b186430c7e1a1c01584cf0e6a38346c68e29053e0fb475991f31e3238fc56a812114dd0fb64f0821100020c5c163918708020fb2714c68707b236447858a49066a0aa445f90e71f0244426c6c01d18361da42b384f10cea435c2f4876f006e3f0460687630c8218fc3438653005630bc6258a4b1e3a1fbc420828f056e0ad435181a3033204842558e4f23f647cc1af83851a7b3e3450e8955237e334c3058cc899a72dac58e8ba116a6399c5c04cc997ca2dcc84b8b88937f0784524834314d507861a0828b07fd007600e80170b9a12fc2618c1b137e07843244a5f8e6a1dcc5bc8cef0e8d26fe45488a30c9e2cbc8d883eb14bd07860f0801d097e130c02389be992f454c8d949bf937e3f62638c875205d26fe2e684e5137d2de68c980011f72474c8ea8b6b229e2dca540c597103d25a619a887086172a045c74263898612f400c84cf0e6a13946c8830a83c33f6400e84bf0b9a193c0a18b2f03c21a1c2618047183612f400c802b099e1cd427282631b22004c2cb830b8e8e25a2148cb791e622d1a131c4c3097a133c39a84e509c201ac53187670616024c13184010521298e143877310e621c41f58ef1058e0b941708a6296f33cc48158b2a861b439c186806a83c3007425f81e11836173400b8b7894df2b8467789e194de45ec50e89e096f31da47bd84f100ce3cec32743ed96f230c45ba41e19836078445c88a283c33f6400e84bf0b9a193c0a184e100d6130c60d8d91165e011c00b802b099e17b463883d90ec61dbc3b486870e6a1a8c15483351dae46c41fb82b303c10aa68b4816322f6) (q (ReplayFast.packedGroup 6 0x10d47a8822d225a04644a140bb9f2a0ce406d80bb21ad28e653c814d0a151bb68b2863e84f73f642e38c1b07660ccc13d80950eda1bb4114c2291f891bb637886ed1b3509ee60d8fd9011628e439a916104f61c9a51cc333076621d42e38f211e6e3c6c69a82891f2a036c86b8205236d26fe5928b5b14722e22302cbf9165a2d8c8c68f3a84733adc5f240d7983608e4365876d006e02544338869110626fc1148f0b0e06080c861853b0a6a18140358085010244c406b81411f66042405f49ed8d961c0c4f6820b0406430c29d86051e2a386c0404605904236c211cc6cb0eda025443a83b3066638ac78585cf0b9a1c0c11c82030072327228ad1bb15150da6045877284f70ecc12b851517f1022e60d87690ede00dc045827b16ee2ca41b485c722ce000479b8b5f15b22bb422e832d161628741ca89551d210da613d8ba1176618145e1427b8116306c3b7876904f62dfc5d483690b8e2f2c27e8be517de1adc59880011e6e30c45b343699fba09ee0458c1b0ede00dc3b48fd90b8e0da413d8b75228a00048c88f3715b109ee2e3876f0ed21ddc01b80011e6e2b6413d8c47163a2e045ce8ac323062bfa13dcbbf16422e145ab8b0304f633f47334c47988e31a657a860f1649311e27e86b70c2631a256cc0e10792311a1b4cc1b1fb21dbc3b488bf06d22dd45ed8bc100023acc56c4369983622fc0458fd90b8e1dbc3b48f8d163a2e745b58b9900023cdc7598b5315fe117411080f3072a355c6e883689f1b3e345b7860b16e53ffe7ff89cc9f1b306c45f808b1fb2171c3b7876900023cdc7598f8d23ff2efc8fec62516053e367c691f38c262bd27c6c6b70c2613f45838c3115f13ace2e38f8101c23e7475990d69e6f21d426b4c6995fa31a457c4d7d8c0a2daa618cd571b9e42e226bc3b31e420ccc8f988711f161b5c8dd408b98361dbc3b4873522a6022c45f8845003a3cdc5bb8b2917ce2f745f88ba117ee2e343d684071afa3fcc6188b45142a135c46f8bb304f615f45854f379836022c45f876922a61cd47c68b7f17523cdc5ca8e19143a37346a08bca9f1b022c422801d183622fc3b48fd90b8e17ac329807d1412330483488011f19022e045870ea3f7182c5e1408b81163f4a8d2cd41144f3fa44e6408b8e6a306c3b4876f144e18b440d808b178a182c5ef408b8c5a1cd460d87690ede289c8a9881b0f5a20048d291fb1f1a428450e808b1709206e561881aa3f7200439a8c1b0ed21dbc5139153234a200400083c31fd214544e68e29061946965b78d4113a2287c8d2451590ea20041998fe9139a286c6c1805f042e113428a4a2796ea289c68480009ee33dc45b651e190022f128edc8011745475e4008bb48cf31f8c33c40cd872a0d9a063c0cd018d474e3f282010e0546fe5bd8b191b8a2da28dacbf317222d8c7338b2ca3672f7c0d88b0c9fcb08247f25011971e0e4c5b0453797822f1c7be8bc30fe22f1a0a6c087002e14dc0a686509e3b15548084ad18b8e3c743e98ad1233b0ad46254f1d8a7a3fbc78e907ca33721b437883569b631b2c6d8879a9e7b1afc79e51958cee435c55d8ad1056a1e6a848c53b14e941c629d8aae9287315415b8446860b250c1824c699cce31a485c46858b9e1a1214ecd7b053a35c26d8ca570e05178e32185e282ab05540098db0a07302b40824ef39de62252023c6d70a7a011a411c065104529e62e68a788ff741c45d443b7977e2f2c5b783b717090ed65c4892f16e50b364e889e90ff640e41668830818f031c1da498da12235c24a1c98d128525d64ba805ea31f315c4534cc98bda332455e9128a30f0a3c521517d85ce0764123517b83461a8a136c22f04d919e633c88a2a2db14d4871515b988222a2822c98d123d3b6e0a18edb2089455e4b290d6a29f0a5c0f1513182e205cc1ac512595f62bf44978b12a2272f1c12b8bcaa0a31f2c82850f3868243ca888c34107f9441e17483f8850f0a1c1fb4d018cea35e480d88a31a0239440b690e1a25235c22eec0130bb93bde77b8cc8a17f24cc0e44c0b98162e5a857c42f051e3a6c43683fc95872e643468b9c8b8b2b6c2e2481b948a2b2c5d18801115a206c5614307867a0c1a63ec33b08d2439c63e5093803a17aa844c429040a0cd41ab5087822e35c283ec0190dae441a0fcc1f9051a0b1a83dc6d70a7a29d2838cb6b125e2e02828c5350f81411619a90af00d526561d28d968b5326542d4504194923032736c6d9068239b2342c3430d0940c640485010e2916a661985a9035a1aca48dd0d7123540be020825e8ae715cc38a4993932616a263ec3f907ee050c63e4a798dae29e2808c5570dc531f6147806a93130ad4828481b915a286c4eb8ce1143a271484e8fdb1036365463e8555055a059c2bc89891aa9402e590868d16493fa67f1886f0ddd3f8e4e18ce110553f8619289a69fa307c47ed46ef93ae3384724872318f90f6e50d83db0ddd08a603482289f8b435c2f54f9581b635c27afc5c70cea17aa7abcbf917be3f8c4174f3b96f630f45b14f3393b6287a793c68d170926fe365853d137e3fbc78ec65102de2aea07fc0ff0071366e199870306b6219436686cf1b353c2e37b87d11ea1313e06e835e98471b0438a457d8b8e308a1cfc5750afa279c6e68cc68473313c7858239073d01de60690d700ed3c668d58b6c9047) (ReplayFast.packedGroup 6 0x1b340159116a41b1c0416186fc9aa71bac6a951d7864a0e1c8e950c7810a021c86351bf87a23b8a883c3c311191fb603380650fd942ae8558892a0e7475c5d94e97879a22fc74b48a1879a3b8a187c8bb114241e213aca1b1e6908ce187823304e9367e5b98d9f171136c65bf8db11729408e367907290a3441c1fe431b90b62144172831a9d1b3a345cf461f97ba2c943a482a88c2f408c30b861f160d408e30b8b9c9d1b2e848ed8b1d20462d4a6c3c3411b0d27d64fa8ea71161186e20a810e8c2f185c5cb861b15fd185e30b8e8c937f46fc41785a5137e2f928dad1b516f540563b683c72029375e6eb8bf316521d645d04e9587763a522a0c6510a82192a67fc6eb17ce2e2c5f58b5d173e115c3a08cfea41348245f8520b971a236c5c750a38f4622748515081867611c48404a25944a331a67fcbe717d233fc663520997e62ca43d28e84a40f0e1c1c78b14847308e45a44d8b870e362a902cb5d16c21e945b15051a0a23a9c8288ea10afd45de5c68b1b22ee2e3a901c2c1042948061618214a3df0b1422551d380aa225a8d9c8bf196946b622690c8a34b1a347e151a38a7646b4327464d971e46cc3265187866223428b4c74d174144de5f38beb164e1d0c8b450518dd622d27fdc3350db20a5c7fd9137101e00440a483fd20a23b5a7fdc811052a44da107c989041e0b045214e89866a10b474491871da200ec040807f00723fea744cc59209e1f547444df59bea2e028cac065041632228c8c30322e103761e480dca31b1db41e38a2881bb0cd476b8f6b06b2082c06e806aa3071c0c00e86fe9bbf1d046ef514b88223d9a890ca4905353f9e20a8fe6a227114c17d848aa1e3169487850fd90ea0cec1bd50f1952a20d2611ca6d171113fe27f8c229ec721d44eec3bb1dc5143e3b48f62822b0c941c381150a1d19e6355867921c51f1647788e713ba232c3e2832b195143665e38dd9178536ee43a833b1b75434617d883095c3228c57088a4a14f2d145a190a71699431e29e840aa18714f43d050af9bd63602801c87506760df48018382a12b0df41c183bb0485419645888ad089a1fbc736450f864a115c1c3850e9ff31b5c7fc5059a2262f02810d14317153e1e1968f86a02b082464e827384ee09cc17082469ec71b2c7b14f37939a42e26becd7d1e6d33768418b029507085c63848538e6e3a144e58dd4822b04546d5409b90b2026c42949eb95063374733400f801e004c00889ea9f8b0e7457c4faf870e37941a681eb1f5d3e5e15e885683e71eec0f98c9291d3201c47443db8f4e0f6a0a8c01502a13bde33a8ef6831f06940c748a1914216b276dc7d7215d38a639d8e2891871d0c46147338dae1cca6d9c8771b65293e2158a4e98cf0d9407b80f518cd01e64ef80789d133b6c0354115806604521d7c9df1d110eb61d683ae96f3217c5bc4151a1b20542166c7370599171654c85c485230cd4148418f810a063a450c8a121f93e3603490d0945b0cd45164f7f8d9646527aac5e92295138e0d284e28e6721ac39948038d7e200a79dc32720c908fe43b823e9e2b0cdc8784db38daa36ca767c5c7218d293e1998f968937126c5274aed88fe2bb2759c6cf23a51b9e1a386e685470cdc1514d558a963552748c5e91efd1b1e36486c69c5f12fc7174e1d858a3872331c7cf0cc539c63468ea09cd3028416a4e2b88a2386480a8d26817702ec5f94aa78f4a2a9a2c5c58b10b5386e59e8b411c27183c57b46098c122db267ecebf19fa3b821d7c209075e128413b4dd79bae1d243a08b2c9baf2e943a18b1c9b632d9c7338b309b3f2d6c7338b249b3b1d0c5924d9b8b7e367a6bec6cb1c5532761018f5498db1c441b54c4790ea0ee44464c3184420e3c7098dd495db18541c88af695a3469c52b879e94733b3c7e68d1293db1b3437e496599fa1c9a4a1c8751119206e43a83b311111c9e19683911b3918265b7860915f51a864aa81868c2b0e1c1c58afc8c0b39c45f2450f9322061a089c113030d10fe160806a86ef21d4697436987a2223219fcb810c3e2bf2149cbdb164a2e245ef909516b50a263a48b268117022c7ec85c70cea17b46bd85eb02d60074620914a84f72f0459e8b85164226145e2423996861e945a3422d96862c547428b36829b1aac33c843e81771bac30240958f4a4082045c70f183605343b680950176022c39a822d0b8e0ddc30a86cb15a20cfa116c0bb183605343b68f791f72143c51e8d7c845314342cc414d811605346008bef17522f2c27e8239140d0536045814d173e05565e0860b17b5053612b91f082331fdc60040d7810e468a05dcc1b1fb202ec04a88230b8e022c06b8119078641647344119817602547ec85c7023221944348228823302ec7ec80950b8e17ac60d8fd90b8e02ec116808b012a208c06b873504f61db437686eb1bae19cc86b820b02aa036c44588c5086a04648cd814d0e06142c3d18c110a3a0a2479e89d913ae37344f2837118da39bc8f7428997462f146fb8bde845b1b3c3504155841644844b2870281af025455d80d713d9046603f80830102055205dcc1b06d20f1c7ec808b0e6a02ec8a9862d0e4e0a4c8b086eb1036469488940bb98360f1c2e3808b0176045c69a801d0c9213843f685e912c902ee60d83c70b8e022c4118a3901760a2436c833703f643c42f5867321ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x320c41785490a52263c49e88d700ae072409684051d0507160638c130d0e0a040e28e1e85032e445b186eb11c1071634381c50a36414450e89ff170630a430383b107262d5a0e2cc130d0e3d7c2678308818f031c0e28bff18020a0431a41c58d0e07146018b67172a1d9450e89ff072621f43aa8ba8838b031c383868709b60714295828105f914ae38386870a5607165be8f3f143a286c511894912aa257c46f88c716ca0cb45c985890dba1aac0a6840116960f7453d86e70696071475a452b85021a1c7218f3e89bb305c2ed887c89b7031c463867885fb1d546054281918e449a063c52b018e18d45ff40c78d0e387c29580c683eb24844cb40c789b640bc34380c717da0bf45c588e116b9031e34380c7068e137435c81f517722d945be87710baa3e1a0fac7a50d721a1c3168f3f0fe61dc48b88a1d1436287c6fc89c513ae27a437287850f0e20bc15382531e32152c25a82810ae207d48228528818f137434d864317262d2c5be87710806031a321cc171852176e4fd8cc11e7d136e46387070d0e2b8432188a7080210b44f884db1a5a2fea26dc4db0a37146c5f644db9e2e1d2c35c85db14d22ab45dc8b6517262d2c3c18dbf064a287450d8a231ba6136c4a4903511be072c16c8d8e93e3231c45384010612031e62c8bb5154a2b9c5fd8b6120222fa45a389f1064a031a62cc5db0d372fb417e90bd1bf1176e35c869b17722d945a58dbf064a1b9c50e8a1b134e25242ed834c8d37305c76e8c288c87190c62c8e1d057232e41fd8e0d08f514ae343869b1dee387c60043098a560c246618dbf0ee228745f68b8b13fe13ba661cbfb171e23862778cc321891dc635c87a50ee236fa184c52b06121fcc5fd88e109dd1a6e2e388c70d36300433a8a9d0bd51a6e343869b1c3f300c5fe8b67172a36fc9308e1e8d37231c33a8a9d1ebd031e063869aa3d70dcc8f55287898a1422942c38b23a54a0e0a485408ebb1b243ae8728a4cb2e345d08e171651367e6cf8bdca14b07641204a8b8daa2a2a0afc15f21491eae18087ab1061498e3d582ff106140be8179263174d2e0e5d98b8316aa2ec439c84eea207101c88150b18d9242c2817c74b24c912b6181902e8893129c25690e7086a0b140b98448a503175c5c54ee79dce2dca93fcbdf17b62d042eb8b2483af075c5db527ba4f6194293ecbeb17b62c2459391a114e22e2a8e3d1c7181903a60748b42a4f7163426285409a5b1d2c5f44c7b8f0a31ec8cc47898d7234b43928343029609e428e83f90f1210044ed8a111b29322e1528c8b1aa949e619a85e281d32d74074923c81031b4c36a8080a4ef48dc48d52758d964832939c5c70c962af46b85271977e38a45ed526f9b36269a935c11709d61e742b082df10a93b7e9358bf086270c4c76f4205862a081413b526d808a09c2935cbc5174638a45f4411f806e047a791c73f1e4549a618a8277058621528e0cbf1178a2e8c8e08b2a953b2a744535267828e1502932c755173d498e3a68bec985b497c616807ea4c330043a58beea4bf1b4c36a807e8deb1bd400e51d7973e36945ed5141a3ae1cb261bd14116e5004e3698c370025368e5a08b491b462ce292ec6c909ca408c43883430075389e0dc8e26a4b706bc243525997122e2c5c092578e9a36928ebc6d30a112596600896517213ece9298fb2863f0cf48754237846e0c7a6a9c39b15e901de2e3807689a710548eb4055882a134c192838700a9272e4e58d52a4ab194c7245253837e05c40ba85ec9fff1adc19290b903e23ffa6b2c5c7181a435c6b25157802e00641a28f1aa10703542f7457d8b8e3e7407083c922ae0f242be801d111925965878b6317c22f1c5bd8965210533f65bf8b9517ca2d9c5898b4d19fa2f2a379c1170f3a045c37987a0a1130f1c8444df5972237d45c7484d98862132928d1f516ed493e379801c801300247af4df5971a2e246fa8b849a7313f4110839501e634e485c524d867231fa6b9c509244d120611b83bb090235ca1d4c8730ece0ea2925c8190f41492689881be954f1ae4553524792aa362a922c47b05c9490e042807f06860b926f7cdef115949065ca845716cd44862c985970e510b9689083fe85c30b94170872aa47f2d0c91ecbc116ba3b84584523b84f62f1a91ccc39170148de14787cd0f353bd60338ef4a46b2e245ad8eb5168148ce35c87f31e6536ce2c8858d1b6548c614583fc9e671e1479988ae807700ec01e872e986f141c61b522f866a31fa47ac8bb11e948b645d9078a4570d0487544798112021c2e684790c9148a65a1832516b90cfe19f8b82a44f1cbc6e08728a44b16442c68728a3b71cac2ca872e9f8b2bb47e24781a1021e02686d1db17411e063c08d0ca287450c79c508187764202911d20f1625488635f87869aa71d0c6e248c397ee30045ca8b3116ce2ff46a98dcf1185487e5fb8b9516ce2d345988119240e0c9490ec2211b25290e4288a430682020290dc743146d450e8a18b8c9f0b0c947c24d2d868634b26adc7f71b250a266ad8b9f05122f9a90ccea911613d864348865052a39824f0cf610afe115c4f052178586084a90ac0f315f9484e00c8ff09a1b0cec43a83bb1b7634341be52118fde210282cd0591785483e5858b0f04ae2c2288bcea71eb2115c88b5021a0422e3288bc257171500ae811833b1b22) (ReplayFast.packedGroup 6 0x194341403b84fa0f1c1d98fd90b8a047c3b18873194e00f403e803b17122f6c5ad8679141233047bb8d4480771d8c4398ca7023e171413e83b3078e3f6401e807d0792020401d8c810daa006419a8873245e1a947d681d90afe021c28487290fde19c42008dee8aff076419a847b1d620ffc215814e8103172c04086d1245d0206107857f15fa2c1457c8081161915fe796820f0afe18945cd457f8afe40745eb457f9436338472486251745083e5848625173d00ee3b18873194e047c2e2827d07660f1c7ec803d00fa083c01d85c910e61d8c653811f0b8a09f41e383b31fb200f403e820f245d0ede5e283b58c1e2c32107c6d3135a446c4b589bb13f202063d6901e80fb0cd42e3922f21d61b4c040807d1436338444b8401041e26b472489ba841f083c1df40818b8e48bc369833521d627dc30380db041e191203ec5c7245e1b4419a90eb112201f4226845713c215fc5c586f90d0a49e43c4407d8da6171c45888af0d0e1fbc69a808101b6083c3228f94807b09f41e383b31fb20f241c285c5023e1d8c4398ca70eba18b42e383b5076e171408f876310e6329c449807d0f4613d4368880d1f3600f21dbc6431412285466088df1a262c0c3218891076d0ed65ed83b516e62c1c507858112aa020a3aec27d07661d8c4398ca707920e142e2864311223ddc79a8a1b1446338446f91250ff6184c1db47558d122f62041cb8916b62c1c3938b7281031b5492f8081010634ca2e2c76310e634bc2e2474b977e2f2c32c8bbc8b8b1d8c4398ccb0b891d1643585cd0b9e00ec1188fac8c0f171c19a8c7f22363e5408b87248b8b194c2e2827d0792181c80286531fb2181c32c874480ff171c8dc8a6b00fe22648bc47458c0e09f41e4876310e61d142e385ed0bd61d2c06d869b007a29ac44c8f548d371b4c34d474b8b8e0cdc8754745977a183c58246078ec6181a37cc33518fe43ac36989f88dcf196430692188d572e245ad8be508ae486234dc4bd1965171645c90ee807b1d8c43984f50da23c84926803c8b032d6c1968b89072219e484b91e9141e16044aa8d7f1d8e171233cc3b5112639243d18bdf0da2203468c872b214a1e6a338c3fd07ee06746de465584821cb22edc5db06022eaa321cf41227d18365ac8457170d047e3b18873023e080c467860d0eba20ec443460d8c1a1b243b1811f066e46344398c810032329c87f85091026442a306c11f0406233c3ed87d90f461d8c64e83c907660e143648c89066e21cc00c8ca7107642c410b83730d92463430680e30bda0d7465186a508023cd450e8a1b1446255467088df1dce2254321460d8d92321a08fc11f1fb1176e1808e92823f047c3648763232a1b1c27285c909d33c24035411f8d921d8c439803b0672463408f881b09d243fc28485db0482476a2edc2e11add13a63648caf0eb9047e364876310e600ec19c918d232a047c3f4806b0dfa158427485db1026205430644e990e634ba08fc7630d9221cc01d8f0700ce047c3ae883b09d21bf2321cb1316622e544ca8b7e823f1d8c364887300763c1c19c8871017202cc8c68ca70c8644f41e49249023d190e04385088c1b0904836413b867204ec8bf460790e622341e48f488bb71cac42a82e1048113ee11084fb0ff21c6a2eacf3b238a323a2daca4920fe0fe22cfcd4508ae491c50e41c58ca607122c4cafd170218945c4454b90a211ea295cb4117122d6c22b8d8a8907454c3758cff0a5622b4457848317121a245c3452b943a287c6e689e90e2a2fcc5ee8ba117e216943d2882e8907115c7ac857f16b22d4c9028b5b0d1216948b884831a1d146e1a0923089ef3f3475f44ef8b96420a26ec7b9204d136e0e88fac897307c43a787b712f5097627b84fb1869044619289c1139231144988cd120920974088834e896f2f846ec8bdc887302945ec8be50caa2eea089c415022510165598f9d1c3a43da1d8c8730ece22221c9c6d106931d9c24043099b8a285c740430590da21bc26643018b6a16cc5de42fd802e042a165c9c31fb607ac3d88ce10d7239246ca8f1d069210744d388eb0b8219c2153c0e3076634bc8db83590df205ec2f9428187863d92129d1bf006e076e07183c921aa04a20e4c33506b23dac07182c300d5071679a8d4d23c9061620a84571b02061c6da8a148023076c434886f10da476c39588190f162cbc00841838aba01aa0b5d19d20f9031e0638c1f17c610e460186751ebe001477b9129229205ac268414da25217aa096c18503060d92063c0c717f62ffc3f98bed17c604b45dc8aa7174d04b65f68bfb17fe1a1c316902f0ba22f8c3f98dbf1436275c7be8a1f13d21e94417859f0b4a322c3b840c7818e11fc343862d025a2ff46008bef24c20532096c12d181d05363f98dbf0ee21ae43d28df9143a286c50f9171138a275c4f486e51efa320c4178253054e15c46aa82cb060904b6306902f0d0e306433a85c7025a0e347438f9d1cf904b643e89fb198236fc25b40c7818e04b45ff8bf517921d045d3412d818e1a1c0968bf317222d8c8288a1d13fe1d14277412d825a031c343814d16ce2e545fb86eb072630aa0a6cf230d0e231c33c814d09b904b606386870c5a304c0e28a69155a2bbc5fd8b6517fe16245c98bed17ea1fc43d29051144a43248b892331436287c11283010af212e44af89d713d2)) (q (ReplayFast.packedGroup 6 0xe5c598826f04e20e9a1cccb4d16ce2fdc5f78197089a12bc1c2839716620e641e68c02873311345f78bf716ce2d341c2839716620f2c3144397864a351c4a88c5c86331adc5b3811d07022dfc18c8b310e7a37544e884af0786255c1cb8c02823b0cd41fe4111901a1f2472f87c70f162044407800f0f960e340528197034a067441e883b10721e343f787a3089a16e4088838112d60ff4123886f10d20cd43289217023a22244578841143a286c32989ff19c205f444a84391ede3ce406f8739073104764348887023909c61e8926c823b0f541eb884104e2194c08e817c8223065c41e883b0fde1e8c226846d095e1aac72d81110cde1e8c3a8905716851d461c287ef0f461d4443e83cd20ae2d2a43ec7ef0f46256439e887c92b31e8c82b8b1490fb1adc43e91f9081a283243ec9cd13a6251c4ac8c5d1e2104461c28b75169e2cd43a88b7d079a0f3c8478b1915f61cf46a3822102211d4639c8e208d571fbc3d1844d0d562102373c32d14ee3dca355c197033a194c0be8af301c610e22dcc197033a20f441d87ef0f4611345f385b908da12bc1c2866f0d560c641e18b2917ea1d4471046ab96ee1e8c80345b9889a0e045c683fd066a22bc2dc8b44814b11343d187ef107220ec41e846f08e61aac373847308de1fbc3d1844d16d202944578b350b7316e450d46e788de1fbc3d1844d014a22bc6a68ef2814b065c0ce87ef0f461134420865302fa2bcc07180a48d572fbc5fb8b7f172a0e9c40d8b4d19ee002c59843a78d6e2e5460188af0e7228744e28dcd13fe324c38b83a710fa079410b8b31070a09ba1c6c83b10721fbc3d1844d08023874579838d08de11cc221881b0cde2254529438d88020e34355848f111d0e36200844d150610d4337889517b2300c5f28bef17ee2d9c5a68689071a1b9a541c401089a0e042158a830cde2252541cbd918062f945f78bf70d12305c373c7391bf11aae2268f770d563f4c373903e94fb21ac3cd85910f3d157e3cd87a10abe14fa53dcf851a8929ae2b385ee94d311c47034a2d81be05ec2f6425986061d3c12c4a29a1c622e433e8ee8940b0f24070812494072e945d48b9f04ae2e82500c3fd07ee067423d49fb87a23b924fcc7f71c6527de43a8e9493e321cc3b3888693db2ebc3448bac93c31a246f649df8cee3f624e7c3f91a7a05bc03549c981b227ca4ddcfef18c227ca4cbc4152285265643a833307663e2c04281a1048631c24c6d1310379260e2e68cd492d70a5c888494d8d823fda49ec6ff0dfa082c273806a926314bc0074921a242489a470c9df14b1233e236800e903f1cac8ed881e918f173c2e689f2909b22ec66f47fb808a08123f5c86f0bd504f609e864e8fb7038c2f844aba1ce11b425547b9902a204c00745fd96662cd472d85fd11fd1dfe368877e8f632ddc5c68b5f0e4e2c2a311cbcb0e962c0c59e8b211b02188c7f345fd9982311479585fd11f1179e00b86208b1307441204033a1ae2632018c0310066412453e457f915a0b7445845698ece33aa216c5a50cb2282a1bcc8a30dfa159c54f429f970e0de4591429187863332073c42d066a039c00a8017053e0a442e580db0a0601a427585ee8907022423d43bf978a0254590429f8522039c21685cb01b60efc1058e630bd90a463fd913c83a7039c00b8015052222ec7ec85c7053e31843928f951d123722073c7fb227a039c82781d309a2038c50186fb0be5074e0e980e7209e120c2bf82910b12413c3d188b911761fec2f387eb0ad23d7c2f587b110d6219c2e487db110a35741bb8fad226e454c80686eb210a3a3442682928bcf31043ea80e3208d15fe19a842d05ce0764766850301c63102241c1d301ce413c21684831f251306722871689070cd41fe819d051617242e38ec31c6e17ca145c5eb0bda15a439841d381ce413c1488335085a01a403282b90fca07243dc88810b8e3d7c7e0887081cf0a4445c88bb0ff60cd4216865311360a7c50080e71cc6422414782b505160d5c1ae857f13e60ecc44288810bce1c1443885890da6403489b82890906421427e8e8c81cf47ac0e982b513e6039c0bc88cf06b21b34442888109821bf2073c9f301ce01ac1ac85030ace22144f64291885a229c148829f118d0a4621688a5114e15ac1488335002a233c745806b145a02bc7c648cf80ca05e428148c7885a2294453856b05220cd450082b91cc601ac8f5817903a6140a3dcc335085a1ee23fdc3c9085a3bfc7ec4589917610b45c4858907923bfc4c147db866a10b41ab8359151e262407187b9a1d23e4a3d8c335085a0f1c78a914706b2072406d80e30faa28b40a78085033a0a6c7c9458991761622148c335085a22944538cab09a21f940b7837304060a42263cfad098e1cba37bc6f7189d1e263db8eaa8ec32e7c3d28ba2872f0e5c1109076826b1d84364872e81df08844578d93143a217c4e740c3915e3f346d440ab864e16ec09a80ef0186256c055894c8bbb0c9c676411388ae0e1c1928112801f28142ee860b001d1e0e032828f0e3119062f5864109991d766c491132296123233cc67911151be627e8eb7140d1a061e88cad0cf322343b788c48c8b0ccc5144607889a2a0a2e2d0cb0e5d1606434886701c633ea2bfc56706ba0dcc2f48680823f172427285f11c3a1c0a040ce4b1a8101f62b38682807b) (q (ReplayFast.packedGroup 6 0x1d1a03fc1d3024e01fc01f886317d6171c5e391650ade48ac7e18bf30dd628746e68e29174915be01f807f178e459433a85c70bd644a40a4800501be035426781d31692218c5f58aeb14ca48b44f988990962130c270887f1c1a1a8c6c890e30f463b342b7876516c63d645008a1d070e0c9443489c512aa3cc4633873522422fca431c6750b8e20742f5800501be1df240ec1d3024f19d42e38cc880ff19d42e3803f0bd6133c89481430efa01fc08b86490d0e3f0c50e89c51b9a45bc3d287711bd245a203fc6750b8e17ac89481430efa05249168009037e00140e98abd02961fcc439922b113201fc34386d310fe12f46c887a312421cd44428767006e049c075881d162a1fe45a1481da322167c58b477d89ce1344872400980123f621d8c3d107611b9e86f8e630fca3bf2077c707166e2c5445e845701dd185619281858736061225cc39b1876105425c8a0e8bf70f3477245df9d2e00022eec45d135d14964d28fb08a272d1c59b8b49012a2d0a1a4c86f10d60d221d2c3a515fa354c57b43a5874a0e841ce8b1a874b2cdc1d28b1489ef2bdc6758afa857b221c3be888a84cf2c3440e8b0a82ab2bb430a8b368157149486e403f91720554825803f09ee3f6201fc1551172144c01f8b6f1f4e331201fc5fb12a20af43b1876f04ce1b9c01f8bcf16462f445c385dd167d00fe28986e7117205547d383610bf60af43b1876f0e6a099c4e789b114ba2f9c5508b2916162e348fa8b45007e07c41d0894b19a2100c19388dd10c602ac895906f0d7a177c17b89249363099c15e876f0ec617ec28986e7139e22e40aa8fa70c262c2457a8fab0bba2bda373c8b91a120552289c1550bf60af43b1876f04ce22e468489b282ab17ec15e876f006e1d8c13386e713a63f6427b8ad91366274c7ec82bd0ede099c01b86e715b205543b184f712a21cd445c8a430d26144a373c2bd0ec61b9c3efcba11616184c5e146e7936222e43ef89b101ce28342fd82bd0ede099c5d88b1f16aa2c045b681630d6e0e547b886e6936328342fd82bd0ec61dbc39a8a8313d613dc5cb8b1f17662d545808b3b1362058c35b83a1007e0c9463a49eb92a20af43b18a7710fa27aa53bcf2f057a1dbc53b8a8f963a47cc5904a7795061adc72d85fb04422a3c5cc8b3915fe03cc1c48a7706cd2a3e54186b71cb62a3c57b8d3916792a3e15e8a830d6e396c2fd89510e6a07c44f58389151e2c143498b02951f088401f8c749507099c6104a0d8ba23f62289cbcf16462d645e88b87167e0c9411085128bf725442fd85da8a270e3c2898daa91b72f0c46d8bc48bf722e42fd8fa712a2283453fd1ff173128a63128bbe8bf713dc2d88951057a1dbc01b87630e6a099c45c8ce31452290c56c85bb02aa2f3c5cd8b23167e2d645e885fb07123ffa514cce309ee254415e87630ede1cd413388b91452290e5c28bc117322d5c5908bc316de399c28987df167928a6430885d0b762e6c5918b0516b234e45e84a0d8b7627fe5cd8613160927ae0aa89d399c63f624abcb9f0c162f02289c95713a223744a989c30d6e088485c81f12256144c384415592a20af43b1876f04ce3f6427b8e5b02aa2e7c5cc8b9b1742334c2dd86b714ed055613381551fb213dc15e87630ede274c5b78b3d170a2d5c59089eb1785274e7ec84f71cb60af43b189510ede099c45c89d3168a2ddc5e88b8d24a247b42dd8403128a25744bb88ff07ba1ad48a9827920361f243cf86532219274e7ec84f7057a25443b789d316a22ccc58b8b4f16b216ec2ee49d384ce0af43b789511fb213dc4e984fd0d6e42e43058b2493a727344a389d30b762cfc14f8b7093a7274435b8e5b11f5273e5e08b6f167a2e1459085dd178526ce5cf8b3916d62c745c085dd1741254645c8d011fb113de45c8a291af10c6e3218b6f177e2c0c59e8b8516ae13dc6a242bd857a22e44a8831b114e39447ec898790ce17b205fc0bf13e52566604925e820726cc5a14039820600e24a8c2bd0fc2398c7ec48e396c22e3c5ef901d17a51f661e38358857b22e445182bd0cfa3f6215ec8b9114622940bd806b057a1f6243ecbc30d262f423ecc8b90b150de65998b5d14fe2c5a18dc8b9110d099e45c87690fb221f41bc88651112228c452817b057a127403585670ac63974133831a86f31f643b488b906f121f63ec87691172216c43e87691172238a43ecd75153d20f658a8573167120e6181882516721d646d147f98e9e1e946e289e713c633044e289850dba1dec124927f1b5e2cf23c5c33306fa33d40ca898c8f07139438142df8ad638744e740998676026416f83f68ea31b447d245c58b8a1ca210dc45119b63f3410d4739872a487237bce9b0f06164471746ab8dee2aea337cb891c322dca314c76d1b6d16e619b833913e515ce3ac8e1689072194434918c87af0f2487d43d58d961f1c7de41df948621440ef8343868627ca1d3c0190daa3eb21ccc6cb1b0e34fc7f8834309ca27ca1cbd25d1fe10e368ed872f1f5a3d6c9094381901e2044007400d9c0a0d3c00683530656104c57243198e6e1fe42b9882e84e3021c241424790e63ea2088cf0f170e261c5ac40a58f8e1f2c72f87c90f4611343f788110f1a203c4068839107620f43c5800f033a065c1c680a502222fbc5fb8b6706322d341cc8381172a25ac1c38247242e) (ReplayFast.packedGroup 6 0x6c3e780110f8e1e8c365918d02c63c2c446430996fe2fdc5988b131c162d9c19681190e71058e1c283c30766190c06c81b5068a058c32e8bd516461d0c184416382c6204a184cbd516462dc45c387f706110d168978bb2836b224c4208a0f142a2ba44aa88df236a1fdc5bb8b5f20c62ca200dc7cf00222aec3e387a310ce21a443a84830036194c70e817906e60d6437d83c30c863c248f880d9036a21040f7c7f710f9006e434886700221f4c55d87d10f9e1f1c3d1801b1ea21bec3ed8869090607bc1e0913c85c712bc17184a8867f462c21c8d4e83df21d432180d91eee06d643a88692182486450d840119c20f5c3048ff3067d006e2418875070a0f0c00d40d997ee36c46e891e680371f1c321918b143a25540da8d9f0c16334a008cabb00223f644ef85c701c617b2008c1ef0d96006c7ec85c70fa61c943a281bb21ae2aec439875f10e2004406c834483df1c941e58b7303de00021e5cfd90b8e2aec21f872503de13dc313918483df1f4c7ec90d700361c943e887cf0d963b540f7801103fa08c40f187911ef507be3e987251fb21d1486b85c7157627cc06cc0d90bd906ee43b8f5d1b4227ca0a0c3851db1006e3e787c70e4a2aec3e8801b028218d443d861d0c32460439f887b11821e8c22481ef089a06ec1e5800123563de20f7c7f7115e210450d91cf19c2415c0f78c3688931fdc39f91e3112a3a3c5048cc1115a1aa433741bb8f4606ec22484a905ea100464d4141903a3c0200dc7cf0f8e1c943e987a30d9605046008bff16f62d247ec90570b8e1d145048cc122ca430443a872d1eba006a0a0cabb02823f6440ec5c7087d05063e787c70e4a1f4c55d87a31fb2171c86b87450bda359406c86871d0e27cc39690c1143a286c4aa8ce11e52050422fce0b1ac105060a0900681a7117406941418fee050450d8a1f19c227a482b8c371f8e2ce20a0c5c7115a30f43438d7b0282472c39689f285f3117c17c8eac902b05044f9481396da2edc7b88b5517660cb46ad47458b8e14f427280328e5b21d46b147259fb22aec0a187d30b8e435c327853d0f220d0c1fe913b11f90d0e1a083428cef2194436837f03ba3e2a171c2e3220113be32c8d80887f037c33b85ec867303841e4803703b637c4502819509de042c56c833909ce2acc21f835a89df28141e48df1032a13bc08546eb8b9227ca345c1170d151a8632c89e08d173bec71b87988d0b0c9435b83890e7a400227cc22107121cf427c46418d423ad22fec38f064a17f231fc63f085e315c73188a28c7f229c33f8e8a8c5701fc33a800501be456a310c5bb08eb1ae423a45fd83e202ea23ac32503e211d2219c8731ff90aa6691834a8177061c20a8ec8815b25e44bf893311e6232c02b8c8d0d16170c6af402b9fb2171c44686f50bde01fc4458769118a3b8c05d82a923ee171c2348cf3015a00aa154cfd90b8e1bd42f586530ed21cd403f843317c22f745f28bdf1bfe0aa2219cfd90b8e1bd42f58433174617563058bc488671da4375865300fe10cc3b4873517ee2fcc7ef87a7141510ce3b4873500fe10cc4e88dcd143e279c8d28fc322c22e64737916488671bac03f862b086618fc3d390aa88671a3418640bb9fb2171c44686f50bd6435c2f7807f11161da44628ee30e6a036c219820b0dd6466c1ab8da71a761c0c19b808b01761e8c4f986870c823cfc2798a1d143e37344f48371105e3d5c6638fde8b9f01844008bdd00c220045e180610c163432278c3c70b8e15f40708f9d10d23054278835a8597295456d8a99177e2c445a082cb1399110639a807f0c0a4164132d19322a61bac50180811bee2fca11ac06100fe071682c86050c16280a0cfd117132e48620aac86d1c6a1102081cb0707162d6a074c7b90e5903960aa8af916660e745a840619fb21d9c439807f1dca221c1e6806101ca231440a881301d1039603087ef1fb21d9c43988871dca0eec1e6856f13f6171c03f915d118a204c3dc80e50e5e17f47d640e58b8e040c343819f1bd60394329814c81cb225c072909d1e71040e1188103028f171c2e7865123721882081c1490e8903a60a3800e80c31d9c0308089046a450485b40619fb21d9c43988871dca0eec1e6838500fe15bc4fd85c722ba2314081886d0da611040a3847b00c2045c27586730e4a3dea030c5eb0bde194c0608abd0b6a479472d8a0f141228544aa8cc111be03a483480610f5a17520a3c4410daa21b403f8ee5079a0eec4fd915d0ade171c0a385cf0d0e06944ac82e51eaa07142f54103870a171c39587290462099408180870a1217f67ad85e68207171c00791332242489428389f31cee1a143d18e371cb645e42f78653018247942ea8a09020617f459e47458e8a021c2e784411cb230b218fc3db1879084e18f804512c635dc15d82128b9f173c00b808724cd1df661c84151f8a37f232ac0890ca91d1e5cc8bc1177e2f144de8bc68adf21cc78f44418da61b544f941d3878e309203fc07f1fb1049e0bb82c106aa110203fc07f1ebe3d54002407f9ebe19d4916807f171e2e2401f8b91170a1a34267912902861df45c587710e9a2e0203fc07f0cea171c40e85eb000a037c3be8be917be00fc5fc8bc5024e2fc437c8ba2824f19d42e3881d0bd644a40a4800501aa01fc01f8873245626b44f988991b2212f470689211502)))) (q (q (ReplayFast.packedGroup 6 0x286c6c1860700bd1aae7778b168d5309f4797469b92f20a9213ec66f16ba043431a8b5304fa0f3c1e883c916a22c5c55186978ea62a1213ec66f16c22d7435c8b5304fa2d7c39d8b5b16ae020640080808cdf18d443a83bd235e09f444691530e6a1dbc01b81db0cde1a6c34b8b8d171e2e24400808117091a6e43a83bd111a1cd484d8b41168a020459e469790ea0ef444687350c6a30e45078dcd156230e45078dcd10ea0ef44468735150a3bc2337cb9f163a2e045428b388cc722fc7d38fbf0ede0ce2322c14b017d164e0a48c3e8b1b164c2c686488a833f642e385408c8737446ab46358c82190c30586348c872f6c3d68bde8c832f143d68bc08c6b2e8c3d68b9e8c572f6c0408bc083b703840ed8af0833718ac0cd80148c5702d40cd80168c4f219c2f54623901232f230ec697207518663708cf083771b440dd412593f60ce2080c3b3066627ec7d380e1156e00dc09281db1be2040425181be820b068408246179e42036a304c4bf0bd517363a685a5152a43c441b87ff11e613722e5d119072513063fb84c08b4319147f28c9d0b031b3406d4515877619e227dc81d00fe18ac33a8f5f000a3dec6208127003a198c08b44f789e23f62266c85f0e220d9a260c39b064a115c90e44a1818202fa24cc23d0907053c4384449870e1902220c3470ef910fe3bd8c7a86331adc18c44358e82310a1ebc81124d50f2e35b88528067171c01943c18d6e13021bbc0190d350c262dc851485ff110460d42a7828a490a0f9c73703e509fe463889882c70cdc0b141d3866e074a009c5cd002509ce704834283df0cec53441b39ce601fa0a7c5c9029d036e06d89f2827f04fc4f94145828a27ca06ac0d513e5052e0a589f2816302c44f940bd817a27ca059c0b313e5053e2e589f2815f02bc4f940b9817227ca04ec09d13e5005e00b814e820f005c0834015802a053a082c0150209042e00a810a8223044453e4119942e3692088c7cf14a603be00887cf0f8e1e8c00d84391eee3f744498a09198243647758f771412330430184b681330d0c69f401b822202643b6801115761f3c3e3801b237e037c1e8886910ea17b44478f77118a3f4c32987a31126282466090c12316113416f401b81323d8c04c804502221db400d801115761f3c3e387a31e121bec07783cd111e09cc13b8f77094212648ae8e9f2182286c6708a18822302644338ee3079a3d8c8df80ef803600443e787c70f4645740778b3d16ae2f1c5c2845703dd03be077869302222cfa077ce4f14363384077861324722ce2077caf718722bf204cc0990f8e1f3c07788751fb2004400d87a30d9623147d38ddb22ba375c4da8f7706120cec6c88f1b0b9627cc8328a1b143e33844f482a715d22e046fb8b8881331f1c3e88abb01de006c3e98ddb077211a473c90e702d2026425240ef81de1f3c00d87c703662d345fb8b67166204641e041b38f8e375c077801100361e8c0d988b1143a286c50f895519c227a413f8b4117ba2d6c59283251f7509fe7558bd517a209fc5cd41b380223dda077c7c7157603bc23f801b0022054c3e787a31bae06cc6008bf717b204645d482ff17c906ce6eb81b316922cfc45e8b3916820bfe3448d848367375c17f8b25165a06cc58e42ff9bae47c41bb8bcd1532295456d8bdd16b62e743fb846308ca0f2c32f82ff18a230cc34a8dcf09f50bfe17f841b19350f2e2318893141637b450885a1134227a448c8c5086ef06cc5d08b9b0fee1a820d9c80b0b4a224c5058a0914261fdc3ff87fd115633044db8aa116be1acc7628625036503be3e787a30f8e004400d8dd701de49044dc8f591d4e18343fb837716362d445c08221170a38cc27e8e0081df487c0778ae9171a2cdc58d8b5107830c941c4921c81df47c40778b33162e32845af40efa40e07bc0778b4483df30e420a8a09243233040f788ae86ef1fdc22b921b162d0d165e1874316410cfe6d28dc5170102de05b810686132f1c5df862317090a9e61c88391629094e5ce821b8c1e2bfa0dac0df0241058e10181e281b33c1c78d89f28037006c19a80d907663c2c1bb413b8d262d5c06ec45717090366365801b0fa23b5c0b181b501ba004455d87cf0f8e1e8c09d88670436113406c8f070dd5086e43383351be604fc4f98f1b227904ee3e8801b01ba3b5c19a8abb1a7e04ec6f9816f0b0244f209dc01b066a34fc0b187d101ba1f3c76b81b522ba1f1c0088abb0f461134138821b052a1e4423d81a1027627cc1298ca301c60cfa129c6cb0df6142c266421b889a1f4400d80dd0f9e3b5c8ae87c7066a004455d87a307fa05bc2c0833e836b0cd4365829704063a7c8cb8a0082c7006c19a87d101ba3b5c3e780110fa62aec3e387a305020f0c1ac873107f2113406cc33f22a1006e55d87d101b2038c00d8281078610d4437835f0df63c2200dc0d90036004455d87cf0f8e058c19982a682c71e8c32188c50c52094c6eb81632316259450e8a1f0fee25544f489bf19a5058e5f98b7717a22ca45858b8d17ba0c0c10d40d980361f3c00887c70f460d1419983090c86058c3b680d9087206d20b1c37302c622321b9c3c71dc50c261a2833300360f0c1b9888d0fa210d41e187cf0f8e1db4355830886e71f4421a83c3068a0ccc00d87cf00221f1c3d191070d5610e44498a091982430430b89ec868b) (ReplayFast.packedGroup 6 0x21d46d0809d027201d423082851e0501c622e8f871e0602a403841418d562d42048c38b1c1d012e670804b22e647c2038c69900ea04e2025cce11122415c3d1840d112e3f6401883d900962e245c88b8b10123b040028b8e8097338420688970ca6415c3d18fd9128e0c9c0258bdb17c23b046758bdf0eda1b2c37f81e503fa0d440a790248097012c0388fd919c2103444b865307b232fc675876d12fa171c193894720ae1e8c382408f8d96229a038c891140601b630590588097338420688970ca6415c3d18fd9068e21cc0258cbf00da2f3c8cc85c7008e06ec5ae845d0ad2204c91f8643178101b620689470d92338482b87a30ebe1bfc0f281411c99012e4398ce120ae1e8c4a3840d17b62f843af86c90dfe1f3c760881303ca13945ef8b071c9a0e841c58b250b962d6a018cfd908a2257c6708c3900da1b7431a8031064e171c8818d3702563604329864f0dba2a1a018cce11b0230e43d1895f08a23c0c13c804b00da1b7431a80710ca634dc23f808f00622194433879b0f3e203c71785ea811f1b744a38327068e0f6414f863324a100c6025876f19c2360423f88911eee1d2c28a8757143a25540368ce11b02257c2288d3702b630e42ab8f03064e103c0248947081a22341c28cb119323b4c01888e7038e49ba038c8730ec61b4440684f50f3a01be26292250a1101b66708c39064e257c228840f1b02155c0248d3702b6251c0368cb111de3264781891f038e2b240fb406d80960e141cd806d211a2c9c43a8e3c80db33846c08c390f46012c5068387070a194c1938947081a0f643b7894316aa2d745ad888d09be219c3828b58809733846c0895f08a234dc0ad8c390aae3c0c193840f0092251c206804b0042028447788eb11ce247c49d8905121e47c461d806d1c9a0e74068865d0bb204e403a81cf134d01b60e381f71b02056c228834707b209248ea8e9d183a1a644b680750ffe330409c862f1165012e1a683510736008c0e391f111de30ec20f404980922b1c048808f081a1144244896d1982012a026c8750a29012e5698d1315b501263088aef117a0124060861115de19945678ce115d6230455f8aeb0cca2b3c3088aef128e33842069057112e3b043d187b70ca62b9c56f86cb009632640f28a3d0dfd012e1c4838b15722ad44c391be80931994567861115de01c4037806d009a0124025894719c21034193834d06a20e140f288bd15d6230455f838907162ae455a89fb1f1e095c56f90570eda3b8c3d188650dfd23062068adb197e415c44b8ec115ae1e8c3db865315ce171c56f86cb008e229a45eceef19d518ce35b8633134d1c162f680c106a207948c187050d963d52308cacb0c222b4a332cce11c06199456d47fb8ede13c43fd48b9877616847ec48ab82960ff2276c8c704fe372432744ad8d9622648c1441f923e07da130d18f1145075647788eb12ce2394256841e827b231c0bd8177027a14f405f412781aa17ba058c0190db219c2002c6cb230602c44628675000a049c45440b18d96460c568816b0b8e229c058887309da14d472a81d500d6435c40e85ed04c21cc460641d58eee081c1058ceb1fad02c62e3887103aa02c400285ef118a007444348a7a23243e244cc1fd040e01ac40a8c0c84c31b2c8c18ad10a7605ac70686a314ae1e6c41088730ebe10cc3978c0704c20f4a3aac8c70296193c8b68458827722b409d88ae8d8b181436288990d121d5412b8bd091332f543448be0911f1a4c8574727961e2e445b18727178d04ee09d860c90ff19fc731842f06760a3c78d84a71b8e0ff453e86d9015e17ba43ec34310e121ee272809890c717242f685eb01be310443f435981c20d62429c0d50bd912be43a8d9106763c6c0a782970ce229f4257472b833a005206cc33501b20a5c62a896a8ce31e6c3cf85910a7d12be77a84a685db0fdc3388a0105da1caa253c3f708e611c4007449b864a32a21a2c345061906f645d83c3086e129c2578197093606f241ccbbf16b62f345a0846f160d204e1e7888c901721b436a86d301b62a2a3f9cfd116591e2e36986d501b519ee5d28b9b17462c745cf8b990ec22d4c3108b3888eb2f345928bdf17b62d6c5a085bb0f4a11d2237c5bb07160c9462f42e386661e2c171846f131917563f98ba30baa19ea3f9c7f323e120265c386591729076e1e481da8fb705747c747d387661cf430344e390ea0cec7fc84e28fa32e345508ae314ba2d7c75385fc89c7171c43a8d911b4226ec0a581ef0c9e2b7400784e31c611f3e3af8a9688b31164428864b0c9e163c00744598292318a17bc7f31ef9094620d825112810b8e21b82e306ad030e1cd82f708b2201c06147839aba09921adcabd0b690d6608f820b11fa17bc1ac84e50b71047e1ad811f06bd1df606880031cd11d164fc8dcf1a2d1cfe7ec88730b8e21c2268cff10e021bf40e8883b1c45047e436811f0b7110f6731843d09a11606367858089a319fc73184d104161cfc1ae886d0f0616e239fce63041619fc26885e90e063acc2c0469d8cb21a7239cc2b907f51cb64788c6a8e4b2e1451b8b208e232fa46358bea8cbb197449746fb8ece34522d7c6d10676364468c814f0f820a5c6d98ad5001e44d42d746eb9b8a285c71946e1941e287476288e88d5346bc354462ba2a62f9c8ac862b173d181e1998fe3139a)) (q (ReplayFast.packedGroup 6 0x804105814b1bb5078e0a0803310ca460c10080dd1fb2219c313912909ca02bc2f6414181ba00cc7ec886721ae189c89484e70e6217b206ec0331fb221a443388650022012c06e90d7008e296c7c4853500d605040718203074220548bd8c0c82833f6401988670022219406e90d714b63e2429a8047009607f4035820d1bb6246c0a18a5f09b103760198011009621a4103820b056a08041608c4b1156376a019c8731fb221d4434886710ca137c06e8033101e142c26380690f9a0c740a08f891d361e7c896877715a245f415b82b303c600dc0008ad906ba3a4453c80da83c71dbc42d888104dd050626f80dd00660e043f784d510e621a44338795028205241ff83fd089a0694200864b0ca640fc5fb8bcb22d62fbc5d488ad1b9e38a20a0c0dd00661e5408b853d09be131c03488110fde13547ec84ad10ea219c3bb845d187a286c67085eb0bde194c0f180011dde05048f28cfc83c721cc7ec887510d2219406d81ff03c609141e387fa898f137c06e803307021fbc26a88731fb212b443a886921ae474429a81170f2a421c03591c71046037c89d86870eee0e4c7958b3d16722d14156c5a1143900ce06e84df1fb2219c43282ad09e2435c27b8f890c921e64263803289ef219406e84df09e244e47ec8867022e3c22278c86910ce21943e68a750f361564159885723622152156cfd910d2219c4329277246e2a4c89c81430c9e11640bb908681bb13544398fd90ba212b4434915301ba0ab45f28bdd173a2f6c5158bdf09fa1cec7148a250596273422b8fe307862e2206ec4df09aa21cc256887510ce2f0c5e28bc117962e648f0873b09e21a1c37789cd14360c344578eef01b913c64398bc317822e6439d84d5179619048f08bc522a6137c256887510d2219c46d8ea10442286c6608b2119c2275c3778eef039e36549108e0d0802478c13c8a00855b13547d081f707ae1a34439915309be3f64256887510d2219c31a84f10e6a0a241248eef13ea287450d89c519c2172c27b83d11de6224c44a87770ca619ac33484011e7217ac26781170dd23e240f28023055a02244738a0122fa09bc18a829b038624746cd8fe08b97182c10d45a19b9a184c7148b0889e318d4346887309be3f6443a886709e23bbc4fa8a1d1436325c67084cf20b513c6439862b0c6a1a348a984ad09e21ddc2d08653112642a46f68a0f141245dc66085d88b4318d434688731fb221d443385cb0b4227d22e5c1f707ae18d4346887322a612b443485cb116222b422685d9141e225420083f71312159484d8611138232548e08e7114ba1b82308c1f707ae18d437288e103e21b8459545d9938a373437291c103ca39c42b28b2903e2426a2e5c63510e63f6443385a1943a1d6c64b44f190e618ac31a868d22a612b44348d570002426450e8a1b22ee27146e68ce1078620ac8e044df89aa21cc0e244d590e63f644338865007e01fc33a8f5f022e472432787d70515131e7a980191c6d12b643a84899a222d6a0fec86910ce12b410381fd22f6191c03589c9017d11863b487e91279117e06d8f5510ea21a44328a01232e3e42221c7491a8110de0fb83d7149a2cf45908b85179618545ab441f83ee0f5c59c8ba9148a2c745c0861516a506160fb83d716862d749148a5917162c9c0c28bee881f1f042ae80b0820b0dfc082837a843b08741128b2887af2a44544860b15310cbe19791868743231c40a80be873b021404384a714010e4e3bb82df143a286c4aa800b08bd0e2e368872920e24a1c55742df987a472c456402f86760e4a00fc1f7003e00bc62942d590d6131a157c42710d241e416f88a483f741740fd814e853f0cec86d4299866610dc3b54285806e076c19c88bb1a11091e45f824683f333a40cd41f795962b6c3058ad2839f270450486e5112a0794200914c82b70f440708ab31f3a13c403ec5ef145a01f20a0ceef007e13c440e80d50886397c035831503f1040e3b685a0815314f41a1409190e61b2492e87cf0e021e8c0f2844080b7133c2f9404b8d96460a024c00b183500c635b8bc0801700c44a3840d009601245c488bf00b62f6c0388e4d01222c943b7800b1f7e040a048c3a107122c1c7d38b5a80e307c47778b2480b7012c018804917121da47df8f488093012c7ec80310092257c670840d11220c9c7659057112e1e8c2ab865300e21b7404881e500460abc72e83d511de247c67582491dde07dc40481c700b644a2048c04b00e21da4670840d112e194c65f8fd90062251c1938351018231dc5c38bbd1eee02a44858fbf1e1e024458240a9970e242c5ac407199c2103444b865320ae155c3d18ecb197e012c4128fd9006201244af8947064e18d43bd807117162f3c52c88bf0f860abc207835108ba03045ae8d71003a32d2038cce120ae18d43bd840d112e155c7658cbf00963f64018804909aa01c45288b8711de235445f893b120e02a40f88eef164502a62e8895f128e10341938e4d06a21df41c583a116b2002c591407199c2415c31a840d112e194c3d1804b1fb2251c19383d90b8e011c0388351018217c400e84eb022e0f5c69a806700d23e247678b2f0b2e403c14c86f280e3338482b87a3081a225c32980471fb2171c26a877b0aae3b2c65f80310092257c193802303e207ac36f88ef11aa24ec48a82d50256192c34380710282) (q (ReplayFast.packedGroup 6 0x2c9477784b7143a2e744cf84fd0c01018e2dd84ad064a21a42ee877704a2269c4cc8991143626a4507806284a316ec0198f7704a2267450d870d0c0109462dd80331eee12b44348ce1134a225c31c8401025635a41fc8a1d089a25544cf830083ef061c0198f77098212b4192843b0b7632a4038834710d207dc2ee877704a233844a389a5134e3b2c75588970d3a470c31c86370a9e100407e812b1ad20fe450e844d06d509464a9899d14360d9c30087131b5907de0c380331eee13042568325087616ec6548071010621d443981f70dba1adc30289a71dde254c248836683ef29540198f77095a0c942dd8ca9173a13f4300899d133e33844a389a5134e2874449889704a218dc4fc854f083a07da038c40509820a840c3843b0b7612b41928033010621cc43388650ca63d0c32c85ed0bd62c1c06f84cf00e22f6c07782c909ce19c406a828d00d501c636e86b70c0a23fc777807113821c2459244c190e60b445ee443d8c062eb221dc033072b25f45e641879f3e020c7d181871fb20e54202c60f1e8d0e5604183c310e621a44328391241e2c2c8c68394872321a44338f9d221e03845358c78830f061c5ce8613018a198c58341878c16183c57f86631fb1020e2568083064a0cb43bb80fb81ce3f2a041c0831fb103767ea8baa810721d401f818700663ddc4398e4f143a255406e80e701f610141c88083177d10163d88bc287232874555803f12aa039c3bb887501f61c9c51188df143e27a425687f7035a1d046d284050c161e8c58188a9072210046cb4405943a10f42d091fc835b086c5cc40fb90d2219c1e48f9d156e227c20240dd90ea00fc0c380331eee21cc7278a2311be287c4f48a1b134a28744aa8949112212b407d899101ba29345df8bbd17862e145e38b3d129a1b0c35b87f708ae41541c3870b1c220abc5cc8da50a16153c32b863681bb12b406e84571845037643a80331eee21cc7278a1d095a03ec4c885d11446237c4aa8949143647c40d68a5517ba2d045c4852b06d63b841c384c101ea240470880dd1bca0d3c20980d0835b3d2c6a1899112aa25240198f77095a21cc0d682d106d7267c4aa86c30d820aec07a830198da18020d6c1ad070e29b20d6cee10ba226941b18365039a03dc07a8a6d1202384415780fd01a20d341a78403035a2f4432b85050c6e04dc25d836b122906b662e80dc81f7393c51188df144226dc50e89551292286c31980fb0b762e1c30685f51b1503ee5268bbf177a2f0c5c28bc7129a170c22b90551b160e1c3fb82231c220aec1b5890d055e03f42d186571a1e3d140d680fa855f104c92d4187807e00cc7bb84ad10e622ec157843b0602176c73a81870baa22dc50e8a1b143e27146e689d713d247c43178a4d177e2ef45e18bc11ada2f144a685c31d4a1dc43d285370576369434d462fa3e21754180885d0c5e16ec5e68bd117a61be439b87a51e623df48188c8a8c672cf42dd8b3e8c5f2f9c3888b9e88770abc01f843b0baa39d47ec42af917612b4226845d055e1dda21dc0331eee427c50688730876454c73a8ebb176510ee45d8eeb030f061c33e8e63199e1f9445241878876228a018c031178504561c3818712aa0452313c2bb01f918565f5803f17dd184635b88670d0a3cda2ffca4d1796044c59e43d78d6e3eda1cac8731bae00cc54783d7072913365948257164d0f5e34989fe872b12b406687f71369033611088ad143a25546e687171d4a1c6c42f80cd149a2e6458183951b2635fc266846301da0972066c22109fa2bfc2fc80cc865f0f5c19741f783ee1f0a2fec1f71f0507560fb81d4815b0f5c0fb80ac815707dc1eb80aa8b9b0f5c0fb85cc88cf0f5c0fb84668bb307dc1eb85fc88930f5c0fb8448817707dc1eb80ba89bb07dc26e425d87ae07dc12e400d83ee0f5c00645c187ae1d72089c3d703ee044a0afc3d702bd16a61eb8fae8b1707dc75c450b83ee0f5c3e2411587ae07dc08a44f787ae07dc2d4418783ee0f5c0c344f183ee0f5c86744df87ae07dc77644d587ae1702263c1f707ae260201ac1f70069117e1eb81f7129d0e861eb8f6680e70f5c0fb807286d70f5c469435787ae233218ec3d711a10aee1eb88ca856f0f5c0fb8c32856b0f5c0fb88f6848b07dc1eb88f284170f5c0fb88d6840f07dc46a405783ee015a100c1f711d505060fb8c5081fb07dc47340dd87ae2322069cf27171100ce4398fd910d2219401980dd00fe050407e87a30fba0b1415c82c322c2034c1ab835d11060f0c90684e508bd034e2ea84ad10e621a429680d307fa1ddc61e81fd8016286a069c8730a5a12b409581fd01a61dda0fec8730a5a21a41fb844d10e6292c6c68a1d1b9a25542ea88410ca6278c256832510ce21948f885ed059202bc879821706d6078c0fe870e83ff182c5ee41fd91da348438e87410bfe2e620f1cf5717e21d045d140fd8282037403f803310e63f64256886910ce21948c181e5040e082c15a82c103c6194c07e86fd0ed217548fb852d22c217bc1fb8325018211348f88a4b108225143d3834f07122caa07ec1e3028200cc4329183040e00dc1608201056a0aec105806901ba21cc7ec887510d2219c37a84e50bd207f41fe80bf0eee07fc2c5888101fa3d340a3810881fb21d443380fd1f7e3eca0ffcceb0a5907f67ec803309ca05044329183040e) (ReplayFast.packedGroup 6 0x22ec7c04105867a04121d6c3ff05ce0b921d3c025066a0a5c241439f966e1bac59e42a387920a8a1c8c03703b50dfe3d28ede86d72144062411982323a8a180c0e11cc6227c1804359829e17c2198c7f70dd500f6034803c809700440254301878a447a170c0db0bd90a8e07083590546053a159c8170f410a9e04480851ae50a865e083bf17090a6e044887120a6476a146c3d311190a1e0fb91de846f1b246e182e1046d098e427828684a7384c59e4251960e2efc5ad80f30a5508c6118874f153508c6596873d17e507de43b814f047a0b5208fc0e1078a082408f411b90ce046c0a741419e8a15242b88625028213da0dcc025237e0114673856f075a40520d1cb990eb22f1a0ccc1870eb2063e1298b98830f199c587417d8c1e2c2a09ec13d173905265cc87491785051e5ce8b250eb22f8209ec74917b904b680e8dd11b55046e11883a681f31b2401284d081bb037c0be40cf8d7e1fdc1cf88ad143a286c6e689d70e2a15e479e40c7829613b2062c33b025a003a02aca5d10022982019c5c7010a052406e8019027a00cc19a82e5034a19442658871004a306a019c13d01ba00640a485c70066224433a807f165e35ec2768531031e031c06790e30fc222a2019c13d0236037400c80c5029202142e38c1b0066015434381a50332068c0c782e510da0c8c07c8a1b19c2061c090c65301ee45740a385e90242048c1e8803681f300cc07c89f50eca22b42e782410ec6335a02ac149027a306c019811b018a037400c80870b8e35ec328927b0ca6394c2658d9109060c8c0a380f71412330431a85c70bde03040dc91cb01a617fc6a48055168106e601989f50eca01843b185c4828f45ac5a6915d24822e545b38bef11620e1c50e85ef129203041a78681088904f606e85c7218e14f436b8b2f21ae0a3c74d82c5197104b623982e48237037400c814908da164c096813d023606e40a3411b88da164c0a4813d1af619cc1f68c0d056604b404385c70ca2394c21180dd0032069c2528147023617ba09ec12d01ba00640a485c7027a061e27685ea827b037400c812d031e06642368149010a0b94434886d018a19d486b867308460fb415984ab094a04f482983cd1c4e3a1a0a6cdeb01ed04f60cc84a5010a04f460d8a6f117e207a09ecc1b117e0f34302878320b104b623680dd0292171c29e8b2f1d9e435c14783ec81ef18d444940dd9836052406e8d7b0cea30341a18a4908da03dc147839d0852100423981a1089a194c2e380331b0e02fc06080d522ba225c5048cc11162472c06985ff09a635245a040dd81ee0d0c2e381a50346178c06e8b2e81ef171c1a18087250606942f18149029903760a483f9149214d426c813d00d503160628c1a819f006404285c721ae0a6c59785f1197214c4871817721ce112a062c149010a171c0199023018a435c6068b2f034a033c2f880dd0a6214f4035829b02ee32e206ed02301320a9a067c5c709ca026489440c5806605242e380c509ca0d0c04c871f149103162e38033204605240628a4910da0cd4906876d04c61c0c1628738818b00cc0a480870b8e11340d2847308da35ec06286530cea1d7c3b4876d01ae3dfc9418d8d1186292c3668a1d141225a46e6852d1b020c2a062c087241a49d4366928281071b3436788aa80fb0dfc1be8217235901d6463814b0c9d01c67fd8ed7051e052c08e40638f6a1ecc07e40418b8e1162012c08300c63e8c0318041006612b4439802514aa2f345ee8b890b76115c03a8071022a2d0203ac0c5004b01045558063095a352450d8ce1004a01c403a86591b023d2a03ac071006612b44338a51167e3604554811280e301c4041887510d2219c0ad8338804b12b40318d491436338404180331eee10e484b90a9112e360420b8419087a020c02080331436338421c889708021ddc2ed89a5143a266c038810d1eee21d443486390c6e04ac2a783f910a211ec0bf8075026e244c48a8905040e033c0128d0680eb00cc04184390bb6286c03184ad10e60cc407a89a70c0609445d9407180e2018c2e58b0680e31014031cbbf00c6020c5e5803300822e143a58f77095a351450d8ce11b022cf443488671fb22adc070807d1f3901060208bbf01ba00cc041804117962efc7bb8873178601c4086818723e21fdc4568a21136e287c4f48a1d12aa03dc67083cf0e962ef4526847f095a0e445cc8b3d0e8216946ef83251d96096c21686b30f7a17f403a812d0712162a0c3c07100823f643318b3d01ee01c44398041178612b44338fbf1dde1da45908685178103de03883cf010601045e580330e9621cc5e18bbd1eee12b4433886514363cac4588ea1115a1ddc2268bc50fde1fdc8f888bf01ee10048738425112e39ac504851d0ab615744bb86370bd6176a07bc86910ca39841478f6107f212a467481b91cd624c40354071808229fa031d0ed160501060418fa3030e00cc7bb84c1095a0c9421d85bb19521014150807100c6350c07b80f50bf207dc2bf89f91a520ad4472828d23e23bbc305804106021da47df8afe860312b44338b1d173e13e4342892a851b00cc7bb84ad10e62c1c25b8eef1f7e2c945ce87690c222f6a0fbca1d1436264467089a5129a1b0c44988970c6e0c7420e841b0a9e0802031c18700663ddc26084ad064a10ec2dd8ca900e221cc0fb838900c6))))) (q (q (q (ReplayFast.packedGroup 6 0x33bc11e830901b6075c2d98746813b459412b91671eee0184805874f21161ae42ea87b700b21a1c00082f9013a0f6c1e180911fd2472c20482f513ca11340c8857518e233bc105823d131e0c247ec80db896245942ba805907863ddc31680250afa42d456181950f5212942948401087d02768b2908b0baa1ae418f4091a2ca01641e18687211617544188fe913c901c649a82b680b301647bb406982da066a02fc7170f7e42b202cc2cb01a6009444888c500b21ddc02f91cb00d21dbc038803b00ba002c4a98a1b20aa0b7c10b87ef0efe44742e7908a80e30b2c44888c500d21dbc02f91cb00b21ddc069836900e20174005895312de09443468cdc80e301a41658891118a1dbc7ec83690b8e017c02c877701a6009434383c70ff6011486b901500e23c847f78c0d1a6a45d414e4071a11618d42e790a080d301643bb805f23960cb406982cb11222314805800100763f648b38e6712a633844af85c708a21a1c881405f80b21ddc1658891118a01a402f908b00e200047ec85c7004a35f202fc0692016034c02c877708a2101c01286870122022c8b390090d7e200402f8a1d1436373467080491b2a01748a283b3066632745618f8b132a1d2422190b5144a06044018a4d177e0274348825c812301a402c8777059622444628071a05233ac02e40699fb20eec1658891118a1dbc06980590eee114420380250d0e171c1b48045046601a46d0807110da1b2c36b8d3501220174102882301b6111c28140918ede0da40228777068e002c03b8a1b0f9a0c5445782770fde295c93485590f3901c60128da10eee1a1c43888a70666260c29e805d025620cc3f78e2a80d31dbc1b480450b8e422c038809122ce017c50d8ce100923654034409187761dbc6bb88430df501c6845807122ce1b2403040718ede1a1c400805f14360124377806980ba22e48a240598596224446280d3004a1a1c7ec80330b8e01a4845805906763644038883f0f72402404882731b760eec3c081dd06fa164422686510c92292c0a5865314121b34724914484e71a1c01280d3059622444628fd900d201c402c883f2012024401987b90b8e3644139867681233f642e380331c5a42d432885910a8101c67ec85c700b2364401280d3059622444628069006601c40488885108a00743b187690bde19dc337903881230b2c44888c5004a034c7ec806900b201c42e38d9120120244139c3850766017420a900b21162b0c1c786c908760f7c34681b116050246012888c80e33f642e38d910676422c01980250d0e1dbc1dd83690f0201140388e2d1b76291c1be81dd089a0f9c1f9814b1496020c23c8a0924aa4512038c5c70ca230342c2926880b3009406982cb112223147ec80690b8e472c02c91670ec600ec02e832500e20da4048806080e301741658891118a1d8c0698025201601c492e80f880e30e1c192841508ae451431a85d90042323a02cc0d32396115c01282cb112223147ec80692116171c01986871002017c50d86ef228a1da4811805905460cd44b481090d9a16043224059a396034c012805d00b236e444683d1201501a62e380330d0e246c1c08d8700d21f34147907b137609cc3ce80710296194c29d805d14923604007844d141e07bc4aa91cb1b16134c07584a08877171c012868722ce00044ba8777089a0cec438902308371b340a5904087bf2b0c2e3900b004a1a1c5df80010eee0cec43890230d921b348b3813d029613f46068a6314490e3e8a286350d2d01668e580d308ae28744aa82510d1a016430d8b0284ab3ddc343825507be3a0c191875123950016008800485970b2c0128886867f009420d8fd88597009434382cb1eee1a3419f8939071e1e8c3d387b7178a45143af8fd90116106e2e382731a7d0e3e49c868d1eee1cd40698687071e1ddc045876716422e6418190f4871f24e43468f77004a22443438fd90b8e10ec6c389bb0ca60e3c5e190590fee106a1c7cfd90b8e1d9c368838f1b2210da21dcf771fb224e434688910baa106c82c8235071e09ea20dc9390d1a1cd43b68b990e4a016431282a316050cfe165868d1eee1cd406980250d0e1d8c3b787691786022c7ec8b21178210e45e28641210a2a143e9805885971cd4069833f08361d8c3b7876917ba2f6c35b80250d0e3ddc7ec85d108722f7c1498a2b05960ecc30344398066171c48d8d8707021f34147907b04e61e7445585591f2d106e5df8735004a22443438be108362f747bb86051fb21db42e38b9d164a1cb45ef8d3f003609ca216cbdd17c22c944e5837088371d9c3af8b2517b612e45a08f77071f0cd47ec873f0b8e493c3c585ee867f034c3438777080e3ddc04584510ec61d9c3af9165164a2f6c000841b071e34248e54143867e369458e40a9973a49c45ee40418b8e19d48ad8143151a02a402041518cfa398c33a90e302a2146a214c86b0bd90a9600b80ae815b1fc479e922108ee20c405682a4883b2b7435142f98ffe0be21d5c069062e0a3c05883aa83f300941dc8cf308d207e464f441b8f6e0c0c5194419804a38fa202c33b01ce009436885af09061f5c11e829720650fb672385b720550f1601283cd1999084e3b383bb0692084a1b4c02506d10efe364876903ee229a040c74901010b8e182834285331b2426d86fe84d300fc1d98299117606f413482e2867b) (ReplayFast.packedGroup 6 0x1eec5fb807913ce24b412c88a908020b640414079860607c41cd82490ca620d472385570f7601e2041ca5d07c20d4c0e5815d0456249c10040798f4611fc454882908020b741f083530ffa116c3ed401f97e60c0c5f38249046207c41cd865312e225cc4b6892d129227a4660825904be20d472382db0f461edc2ab87bb17ee2f74454840106a61ff40b2903d003d01565f3824904622fcc0f8865300f201544b88973129227a46f290750196391a02acbf317ce0924118807917ba0c0c1cd86531b1201544a589e9106a391c3db8bf708ae20a202acbf317ce0924118807917ba0c9418181f10ca638546f290750802059c5fb88a90f4620dc1f689e30aaa115c02a8cc11a3e3e3a03cca5d06060e6c5ee808312e627a44b889490ca607c403c8de520ea3a14065c4011b322fda03cc8270aee07c436e8553064a0e6c1a38303049211fc52e89c5125a25244aa897b13461b94815825f049e47d41a78e1502ce1aec30c8519019601e41d081d501e2131a041c6b1091a059c2e04055873607c410e845304b224a475a40538d9e21b451f820d010600f2028c2cb1b02283c4a48891115a35141a3827500021ddc0f083a5082a0e5402980511455014e458844d074a05bc191833b06f20b7c72740519b02285446f8a13136e283c4e288ad0fde22c422d857f082a28347e1859d00aa0b9c122893f028201440298153035e0b3c359848d0b36082c28b82f503d21da488441e9a2b218d48a981f10dd1050612a89031222360450989b7141225dc50789491162116c2bf8415056a000c1948137069a0d2c31d80d103d20502173d05f100a2fc215acd81141225dc458845b0afe105412a82b51222135431c829d05f105be1ad85ed02de17ba0f0c347074a224416584150b6221bc2e3814f072a00043bb82e7116222b430e9065089a28ac32c8d81141225dc31b8d690c7215ec095825503c22444225829d02a60be68e9832b026d0b9e1a3889100021ddc2e3839510d60b2c50e8a1b12aa37346708d8118721d2c32c87a317ba094459284af1e8628ac35f8443173909d644882cb068e009428a82e710d621bc7ec84830b8e1a941ca82750eee0be450e8a1b12aa3384277825085f341944fa42e79122009433c8515070a01741658fd9068e0b9c50e8a1b129225546708d810ca617b412880c120323442173c2cb1a8a3cba0b7c5670d0605bc632427591220d1c01283d90002002c28a827484670cec01985c7004a361c1c084e31e36277c11990d685bf00943b4839885972aac5c441ab984e026208ac1ab08b625d2031c415141e28746c0889505961984031411388ae044c08a80c10b6217b2165c61d0d2a091204fc09f06c9090e59e8bc1164212e45c241f9804a0ee423481f906fa0dec212819b09b207bc12142b79d3e0a5c0f6c72b07f9010e0218f0503d902f61c48b1a81730cec01288b1115a11343f7909b1cda1f1c28786cb1a7e1e6c61780bd052a02e4801418b998225dc45888ad0afe18dc31c818b0af6119a14ec0a102ae04da0a6c5d5029904e609c8911056d09fe01288bf206d09de01f91f08013002421381f884e700943f78d510ba9095630e857f056d08ce72f828f02961e740f7853b001d082e682824513250816138855e83231d7c62340db8a7e1e72048c7370d6e269c47d8ac5133217dc4e689e513b60b3425989a91d4a0c643d580ac81170b9c8524077866e3fd202ecfd9013a422c02c802500ba0f0c03b88bf1cca091c833900b0512459c3548687228a200471c8a271eed01de02e80590d0e3ddc35280770786009444680250ebe022c2b286f112d101de04e80da80bb3ddc02c8091079a02740128e97046a1db48df80450626435c2ea85c700ba22443438077181a1394273887900d60e4c6b188148123171c02e809d211601640128687201600043bb8191245606548a28091117e3e0456187531fa2271c50880f70ca609fc9394195a4560094364875f072d0646805805d00021ddc0c891cb07120c9402c809d0b8e422c012868722ce20041108d93089a06548a2902303ae120c1a184e5040a0f3c2f342058d0e027484585c7201600043bb9167100206448e58221032a4514012802a83af21b420d41958d7e1bbc39e8a728323171c02c80250d0e0ee42348d9106760a7c0ee819104860b9c1ff83f70296108c86b87748323027402c82470d92036e0489144813b00943438f771fb2171c04e801100961b2c19f816b15a221c43bb85350b722264000409da28a02743bb8f7700b2009444886870b8e036c3688871032245943db81950b720ccc29e8fef2396194c339845d24222aba0cad14500b23ddc04e85c701b606448b287b70eee0094448805d0092103482b8a1b141225746ed89fb0ece084c8e5845d187a09543f7867307150646368802500763a5c3b184f52366455c14d850881b71ddc7bb8059004a1a1c8b3808b04ae459465385de813b3ddc02c80250d0e3f6448d85c7051e02748b3825722ca22fc21c409d8da221f429e82b32496102a048d16504ae459c3db8f7700b21a1c8458061201602443bb8fd90b8e027402e85d71382271c4ea8a1105ee1c8c449409d8786202c9174091a2ca095c8b38f7700c2402c3a7908b0d7217543db80590d0e000404e83c301223fa417a89e5143615d433682df0812117c226898b18e2)) (q (ReplayFast.packedGroup 6 0x50459b41f58baa07d41254157912200941d9902902ae467a0f3c20b03cd068e115821d0eb2068c1138ba2843b08ac10e8b8f044e2e1210ec21d0f4e42cc4478bc484572cac59082278d263af210eca37073d058e7ec833b004a006c1d384830196058a09cc1391041082e7ec87a30b5e18d20f3c82511220e547ec833b0486079c2ea85af0ea21fb40a791ef056d079e7198a1b143e33844f48c390459050611e8b1b0dba3f641a38141171e16bc900815c8283148c7e8412f8d3e1662062cebd1b0210541cd8a091bde33044bb8805028218e431b802d04aa04bc29381e706ad02160438085018904e62388138840f29f462b83fc83d72f845c48bdb16822f7c4c28b24801322ec00440d194b21cdc65d40239b9a182c93840218042008c1a94035a2a600d445d807f1eee00fc7e18a1b13ae287c4f4807b067603440f581ed0802288c46f85d5004a09e40ec83e506f60e141dd83bd24fa1934641827683db00fc2ea807f067622a43d181ed04f21e1c0f18bf883db07b41fb41eb804a082a068c0250032172488a848280f701fc7bb803f006a3f0c50d89d7134a22ec34f80930baa0cec0128653113e19fc33e815109061b6c26484cb00f6214469280c480f70e5409580170c720e742dd8279178e2f146418bc0806b01fc19d8025001200d4731867f02a210bc24188a50db60ae41fe839d002d00d603f8f77007e00247e181c71f4e0cec07388a3153a1e8c73d822b04ed000e32980350f4622a4200803f245a18b4073802f1eee09dc00187f705e63faa001c557115a28746e680a90cb6000c5cf8a4516722e645d084dd0d6e16ec27f89910a220cac15d4003915a28746e680a906c217448fd88ad143e27a42d288350556288c46f8a1d1b9a25243058b85167a29345e080310ae60bec07e8207078201ec4918245120e089c22d8003065207ac77c80d106a100d601a803f0ca618b402d802f04ee3ddc10e8bbf173237ec5e1421d843a22b450e8a1f1b9a27a441786ad015108763fb82d11fd500be017840480b700fc8f8862d007e48b4073824f049622a421890e3007e175419d922d01ce287450d8a1f03ea37344eb89e91eae20bc7bb859b00b627ec8a98ab10f0a1dc428e84cf0ad9016e109821d1562016c3b8424f807e175419d922d0c5a039c73d8f770496287450d8a1f03ea37344eb89e91eae093c1098ab10ee2133c115424f9eee227401f8e7b0baa0cec4fd915315621e1c851877104f211cc26783fd0be61cac152424b8c5a3ddc2ea8e331f8609ec4fd85d51eee3f0c109827a806b00fc329922d0c5a039c1ec826111462a742ea87a31cf63ddc01a848906763e9c0e3824b089a47c4127827b03ea38ca127c02504260eec10e830706b1092e2ea88b523e208ae50f89e90baa20c417a8a1d1b9a271402281f504260eec8a9821d15621b942f881e504da053a0faca1f13d228744e2814324fd071e012873511120eec6ae40358c5a3ddc2ea83610276287450d8a1f138a25544eb89e9006a07d48f881c71aba0ec491f82510e9a06b20e3c8e11eae20c48eb86b92466320c37286310a4e071c84f8c8d065e24da0fac45724b23db201ac5d50c5a0d8409d8a1d1b9a286c8a981f508ae118c2328ea713723db45c58a41170a1cdc5038ea5006907d68a985d50c5a0d8409d8a1f13d247c40fa82a1045a08961928fb683eb18b41b091f103ea175409d8a1f13d228744aa8025195a078c29687df035a48f439b8118843b0094835904304171b6c24141f5a2a600945ed8bdd10722efc39b8cad08e907a629385210c4d07863fa90d0831b104c1a640a38db2413201ac0350656063204fc0a3013d075631f889b1a620a3c73141518cfe05420e5c25d0e2906be76b84e70e06080c1aa835880d30cec253806907fd069620a8449064a092a0c6c5bf134d059617881a50b2e003a0b0c46b119d055e2348cd9149e066c61f405f8d6e19b402f855103ea169a09cc33b05d60bbc0f783f700d20e0a050c403064e25c44b7894912be0d341ee8d2705ae06340508157027105761a0914e82a71a7c0d340f1a44a150a065c79f0f36035c2c88dc08107053c17040478066011c1a1814b07fe2b7414a800e808318fc33a804106861d5203cc0250519010633a8041113a011a016cd811a361054154802d06a6218419486390c6e37bc0ab857b0569015e3b7836880ab149c056401f844a114c1b1400d97ce003401f8bf708fe2f7432c83950fa246a45d98249068e49441198635051200343298be703e20e6c124834708fe007c4bd8a0f00ae251c4fe88950ba6015202bc1f1073625041d18a8500ab2fd401f8bf6803f2f9c200841517ee00fc5fa83a322a61f24454400d97ce007c5f9824904620e6c329847f17ba1a9c358800d0f461edc4138bf7115210041f08ce512d900362d286b10aa60c0c0f8839b049211fc52e805502ce104402b897f001a25c44f3848b1d0a0b7422d83a0801b07c41cd89c512920ebc81585e1001901561f0897b12e1007e5f9830317ce092411881f10736194c23f801f00aa252c4f488dd106a391c12787a30f6e155c3dd8bf7115220a420083e10ffa116c0b08f8e80ab007c02a8bf306062f9c124823103e20e6c3298079106e0fb44f384cf138a1b9442f8619069e2ecc06085f280f307c41cd82490ca611fc3d187b70aae) (q (ReplayFast.packedGroup 6 0x287451187ef1292373446f80a91c3649f46e58b1b16423f3c57a40559fb2009419d8483029e00b636d84c300f617aa013c42f0fae0a3c16382630381006e01289dd002a3f4c7ec80250676000c24186c9007e375c0a78d3f0126175436686e70012039c1ca8f770d3e14347e18a1d1436287c6e689a513d20c2c01c8027042e00342dd802d0ca6227c33e86390a8a0c84095859906d500365908b990ae62f1a001c0151fa60024073803f1fb20cec012801902a2003400186cf18de1a9400d8055005a0a5c08881391a5500b67e9803f0baa00b42964055804a0eec8df8104805b00fc7e18a1d1b9a0c2c51188df143e27a40128dd723e200e40139265005a3a641de857307360c0c10f837b1746291441a844d24c6057a01ccbdf17ba2efc35f8b10805b49940a18e990f4615cc18188a915fe1004538401b8ebe0a1a001cfd9002a3f4c00480e7007e0e54001802f245617541a491f1007e357413d803f03d607d43058760800700347ec833b002a3f4c0a8803f072a009400d83bb1eee0dec082803915aa40247d391f1143a286c39a8dcd134a00b46d08297000616c46f18206805b3f4c01f8fd90baa016c1bf8ab0803700347ec833b002a3f4c0a8800901ce00fc1ca80350baa07ac344801b171a2f9c0168b28806b01f4901821500ca456a016cfd3007e2fcc2ea87f917e1006e00680151fa60024073803f0072286c00d89c3240601f40168b8b16362e4459b85d7171d00b600680151fa6039c1ca803f0072006c901807d004a01a450d89c3143e27a44eb89a5005a070c7ec85d1006a2c545968b2714622c943fb81f316561e947be80cf03c2046402a877080fb1b640ae401b943e27a450d89d71fb20cec0a880e71152006c3eb86d9042a0572034c33b08620f9c0cd8382807341947e14035801a00547e980e7006a1b644b5920302b900d600a8fd30012039c01f833b1f86286c50f8a2313ae27a446f801b080210c401a83ff089a144c1cd8fed23e100d601a8fd88037454c7ec833b02a200fc4548e7b03d9003600a8fd30012039c01f83951fb20cec0128217047a07740ec822f10e216c4352801b005a00e483280cb143a286c50f87a318ae25244d289e91d3e25ac1ba836d025618e431e851d0f421fbc006807d237a1852006cb8d168a00345944039805a3f4c01f85d51f86482c8aa915f11b6287c3a289e9241100b67e9803f046218545f38743164d009e6eb915f22c6499200dc0151fb20cec0128fd303ba21c434f81d903a208f40a88019007e437c00d85e50126143444e87e3094e0c842a28598802b00b41dc8039004e09fc012829f003600941dc8cf3053e11a47ec833b002a120c36680b5075900560ec8eb107fe44d4212801480373f6419d802500361b2c2418297019500e601680271fb20cec1b0802500723a5c35488bf03f100e6016802711220e5436286050cb200941dc8cf308d211fc4488fd906760d841ec9059029a16ec78d818b1412225c2008e9f016a327a016c027112200b401c8605118a3e9c907860f20b100e601680271fb20d8401c827d00d102e66708eaa80d318d41ca8069143a286c6e68ce11d5628ac054406980b222b45158d0d00c7182c8fe4039805a009c4488fd90676009478d803900c612bc36c80691dea030c08b85610d3e143405c83f707f20a5405a80c5804a425205cc47308e202e2061c0691fb200e44488063095e1b64435802506763c6c01381270bd605bc2b1855d08e611c434f850d01730e042cc800e80d33f6401c889100c612bc4358f0d1fb2009419d8f1b005a13aa031c039072a1e8c72f821d141233047ec802506763c6c02c90651162120c09f844d0f1e0ffa01cc02d1fb20ecc01c80630f963b5c0e440399fb2009419d8f1b004e21ac36c861709ae1f6434f850d1dae01a401c8781070214bc2d5859880d30cec67783e7017d018e7ec833b004a120c43883a714fa2b540348cee805b009c4488fd906760094016801b0d9612bc241816304060f52016c891004e00b446289f711220e546eb80630d123f0c32c88c51f4e378405c406397c22e245ef8bdd164a1e9c1988bbe805b009c1ca80250ed240240168a2b17be2f7435f8b07173a2e2452a8891004a34bc28a83a516822c9420a80c3027a045403189491b9a434c0c081ca805b0e5432c80250ed24024697802d0173286c670805184a63604165402d8ed2009469783950d1219647ec9009004e014405c40279fb20cec01280270ebe1b240fb84811a7e06440169029071a31cc27283be805b22441ca88c50baa206c8f881a30cb23d0c3a58147164a2e243d386ea804f0e547ec802502ae00b401383b9053e091c11e814f038e17540f38be124fe27046608e33177d00b67ec833b004a05043b1802d0efe1b4424c402d872a082c0ab821d141225dc6608a0f129227147ec802502821d8c8048213074a17441b083d900b222b40628b4114aa2f6c5928b89160e2efc5ef841503e2256c2dd8c49100a1ae4403802d0dd2032412a84df0cbe12d427840c592ee33041d28659018a2e142dd818a818b094c32c8415004200b41138b2717822fa42dd80c4844f07c4027c04f15e908767558895168210545c441e78cb21a240a641c786761d420a0cfd902ae22444628fa70426071c10583950676009402c91f103ea1b440f384831716) (ReplayFast.packedGroup 6 0x2bc1f983e7089a000c2448e7502c211f400c801b1d2e397c37983ab0f3a060c2f8401ba14e089482c40199cea0e5422687ef101e1b1482c90a7116e16ec7c24015804a00241f88f1b07e6361c36c85c70e56019c33880151cea058400c80a5102e03bc3f64019804a361c2e38009072a16c40958c850a3a3ddc31e89a51436419200ac00907e600946c385c707e23c6c36c819d000636f41024009889a000c2448025002a006c0048d870db20a5c4b5802d007a02c43e080a3231229f42ad87ef02c23bd401f8f7723e2208445b87cf143a287c4aa89e900a2006401a821700b60c9482a80bd06c5016e41e8b368033006404640518006094491a89fb042e00d201ec00912d6315c3d18401089a3f4c04e9218805b0a5c70e840e801300940048f1b07de0f8c19186d7005a053c00d8015072a1134001848907b200f401f863f1eee47c413888b11436287c51189a513d2237c028805b0ca6226c73191890f361e7c37b800f0fde208428e84c502fe1f3c31b863b0b76170c3198bbf149a2f045c28387025a0abc10b81370e5e243c39a876709ba050a02dc025000622c450f89e9143a255478d86d722b622a453387a301ba094491f805b0f421fbc92b81ac80b712fc3f54051832e494a01ec02500123c6c1f786d7005a006c00a839500063f4c01e87a10f3e1fbc3d1813b1436338410e403d8012053c00a8533097e3c32004c02d029e006c00a844d004a0d0c43e803d0f2e0ff40048401004a053c43e86d10d6a000c244803f0c7e438c44f855b00aa462c2f880e51072287406082531292404a01ec05b004a053c43e8343005a000c13880091db6398c01e800f03421ccc4e48c4122b60f943ce403d85d2214462b879c801300b40018025029e21f435a801b002a11347e98009072a027441c89170cb20142004c343029e000c06a8055017e00f40d080090a95016e012814f10fa1b4435a8343005a006c00a844d00061fbc3c98dbd07fa068439980d70802035401f8fd3072a20e432c903e805b009402d802d0926123c445405b9cea3f4c0b08015072a009478d86d70a720fbc3d0879f05661fbc40787a301de014e3508604805b000c24480151cea11b40b0814f003600941a1809910fa0ff435a86d1051e1e5c3c9802d017e01042758f0c8083053c0848a6b00a900b61ca844d13920354035869f004e429c911846f20b1009e2d582288037009419a8f1b0036108423e896b0166185a00dc015072a039c7e98025089a006c43585b1029e0e9c4b58401085603643f788af143a286c6e68ce1134a009c20787c1035e147404e86370cb23c4c44a87b717c200ec05440279a3a3f4a00dc025066a3c6c0018d8712d2389430b80bf0342006c6de8027051e0f942814027823a1e748668ed680371e5c08e8ed70aba156c2f84015804a171c6c380150b8e05848d1853b0ce6435c32890e7051e05941fe886d21210056019844d000609c423d8dbd002a35ec01986a2802b00942e38d8700823f4c32990d720f6077c20088971412330402e88b08007009419d8fd90006171c00a8f1b09c606ec6d08d3f0cea19cc86b823302963f4c63e828f118a40843028a4907fa3e9c22684011dae488c8538fcf20b100560018fd9067601fc00d83b307720ef400a835b004e292486b90e0804f000c03f833b1fb200942e3887100360ee41de83b3002a0d6c716838303ba052c26185ee802b006c1d9800300fe3f4c00a83bd1fb2171c019844d08e2003c0138abd00ba016c2f6402780fe3f4c56e865300ba00b200ac01b07720ecc001807f1fa60cec7ec80250b8e21c401986cf0d921b340a58027089a11c400a8a4b001e14b45048add1ace0b2a013c6cd0d9e052c1728e0d03ad0056001807f1fa63f6419d80250b8e21c4364801500360ecc36686cf029600cc226847106de292c00780bf14122b742f489c90ca61fa444b8e5d0802014a00dcfd900060cec01285c710e2006c364802a8037000c03f8fd300ba0cec7ec80250b8e21c4019801b0daa1b4c0a58027089a11c40078add00b7194c016c91701ed009e19d823f05c9006e00a800300fe3f4c19d8fd9004a171c43880330cee006c22690fd03ba1b6c85a90090cde0bfa00dc00300fe3f4c00a82890c5618d419d8fd9004a171c43886b51496270450486e3224603da00ac003004a0eec446876d0ede1d9c17f400982f6112a001cfd90676009400a8fd301ce000c241801b004e1b4c0178009005a01560a78852805f27ec1094009802a3f4c7ec867f0ca63ddc01f801b004e00bc2ea80250676000c24186d30012039c1ca923b0b7638cc50d89a50c7204ac04281bf005a0ef407f80d5024500b600a8fd3007e039c004801b1fb2009c01785d5042600b40f5860f247500b657e8af523e22c343fc8b08804f006c00a8fd31fb2009419d80030906053c0168fd9004a009c1dd888b002a3f4c001801b0676120c0a78f1b00b617b406a805480b719f444d8fc110fd01567ec802506763c6c1dd888d0e6a420424186b5029e0024073803f0bda17ac4e491bb22b603146dd8401089a0f9410b918b0de628743f78dcd01521c5c70d8b8d17863f3c5854027802a3f4c001801b1fb2053c00480e7007e0cec01282110ee640241d280551e36009c73185ed0bd6030455e89c9237607bc8ad80c5080211341f2918b0de6)))) (q (q (ReplayFast.packedGroup 6 0x547e9809d003600643e0401b8f463aa48324019813a1fbc28e85250c79005e00a87ef001200946c38027002e0d0c43e813f02961e4c1fb80190ca610047bb801b0cfa37bc7e9401ba1c61a0a00cc0251b0e009c00b802d10f9005e01380251e360fd436b80170f3e12fc28e8d87003204ac2f58395002a1fbc3298f770a4a18ea00bc009004e009478d83f5002e38ec62087a3002a1fbc7e98653013a37b200bc5eb0f46009c0128f1b07d60cd46c3801500121384272801b1882397c03582bf0bda410c01a88c5102629bc0c9803d002d00d60128f1b066a410c7e980150fde221c7c08cad0ee6205c40c800f0066027401a403da02e26ea01acfd3072a37ac10e401b804e0fd4004801a804f009400a8009006a009c3c683fb058a38742f584e12059009e0128009002a00d478d803d008217bc270802700d5011e2f685ef09c21a0a020c0251b0e002400a803500320e5401e8f1b066a0c8c36b84b10006030482180471fa602740208055051e0a543ca806b0a8e138417185eb18b6194c2ca84f30fde009402d88131f0220fc390882080b712242dd8fd3115a287450d8ded1bde267c4c889a505623ce430086390d7a350c07a81590c4d015636b83fb0f3e324430440198032312a020c0090082011e31f8863113e398c14783fa80830e547bb8003177e009478d83350dae00543f7800909123f4c3a585ff1bde2e14456840110263e0450d83fb107e338414791f10f1201ac5e084e118b500f60128009002a00d436b8d87000600f40bb817901be05c41fd8047115202dc14a8f0909ca0102028cdab06ce48545c240419fa602743f7869f034e0e040078817115a1f7c82c82ad140500f60128009002a00d401e84bf0f2a38ec2f8403d804a361c0048015006a1b5c3cf8019234e01942f681ab0ca6398c0ba803d0d3e069c1c0800f102e071201ec0251e360cd436b8015000603ac17e8107010e3f4c04e87ef004a00f4445888d025220fc01b87671e4900f61e783d1115a107c21b8a1d12aa182c29540358686377443e402790da0d0c25f8e9a8037019471d828a802b005400d834310da0024736828f029e009c3cc8c2f0a6613a2013c01500360fd41f4834310da00940048e6d00320a540a78003006a003c01384bd007a0754620869f0be2218c0b880b7034d00f600d8343004e12f400a886d004a00247368019029e00f2013c015052a00d400787910f46009c00d83f507d20d0c4368025001239b400c828f029e000c18284e100d601047e980550ca60274028848880ab01540db80dc80ab009405b85ed02e2054a020c01b068600543c8828f060a13840358295006a003c1fa83e910da00940048e6d0032053c00181d50d3e218c05b81a702e217b201ac0350f46009c00d8343002a0a3c0048e6d029e000c2448041097a17c43298e631fa60274028d0a90595010600a879100360d0c4368025001239b400c8c11060a138402088910d16009434f85991096211c44340419fa600fc34f8d24806b00543c8801b07d20d0c01280091cda00640a78035007e07543ea869f1ab2349201ac0150f221e8c013801b06860cd401280091cda00640a7800309123f4c0208efb05c6141c0778034808321b4735817901be356401282bd109604ba013c01500360fa41a1886d004a00247368019051e053c73a8025007a138477d8c2f004e01ac45f85ed02ea221c4248a6e807b17ac786856b0aba1e62013ce75004a138477d8c2f00d622fc5178849110d006e01280091cda005400c8295029e3c6c2418d3f0da21e5c00d83f9004e020c2f585ed1f8215848dd850d00a23bd401e869f0081014601280091cda120c36880271e36015400a850d029e17b48dd89c91a7e17ac7e0856100361e5c00c82951cea1a7c04b80418b32069c00740278012006c1fc8e6d029e0054147817b00d6159c2f78015052a009c0078025001239b400c828f1cc6006c1fc814f1e36185c8dd85b502a600f6012849f0946222a013c025001239b400a8019051e398c7e9801b07f205ec03586530802120c3cb86d1029e34fc78d80030912021c01e80c10c2e035434f8027214e488c1929284807b053c02080be8037005401280091cda120c36887971e36006414a828f027e0514035800f007a158c00d403d804a002473684831e3600b60578428803714340974019852a0a3c019891b21ae003c2c78add00ea0fd47fc4015801239b40128015003221b4861834280333c6c0a583fe802b00247368025002a006478d80af07fd006600c80091cda053c43683430c121e8200cc015001238ec00d801918821a0a00cce6d1a621e6c76b90e321ce21b436b80af0b69005600c8015003715ac2ae879c802b002400c8e3b002900660048e6d029e00942f8887b0de500560048e6d029e0094035801510fa1c6491b8efb0bdd0056004806b1cda053c43686cb1da21a0c01640098006009400483f107e6067478d8015029e052c057813f1a7e00646de802d0036310433e827101b5006e001801904e2006a016c6f30be1006e00c800300120fcc01283f11e3600540a7814b015e04fc0ce8dbd005a3f4c24186d11a7e0f9c244801b0f3a1e8c866806b05860d7401ad0a70d8a067a016ce5f0f3a09c400dc53f1c5e15742f84019804a00241f8801509061b4435a8f1b02960e540a78d3f027e) (q (ReplayFast.packedGroup 6 0x2430f82a3002e182c8f08018802f37343a4804f0c3d00367ec800908fe00b400b8a1d1b9a003c0068ab0804f37344aa80030912115c0078009004a0a8c1b987df18623a62006c47f000600b450d800919c230e40198017143e27a450e8dcd1122003c0128027054600644628f57007206b4314800d1bce4032013cdcd12aa000c2448457001e00945a28b411862094c8df8b148033003c0018009066a0a8c0138043202a0c3401c860f043600646f38b0a806728340078009000600942ea907322b2426c0138335054628ac05c83950b8e00cc438902302121b34322402d801e000c004805d13e900665f482a31619005e7ec8a1b19c2225420b889302ce10043298c3913ae28746e680030912115c00b8018804f038c2c08460802f1cd4012801711190066007800907b2426c5a28b47167a28d435f92211e662ce42a684fd01fa42fc38e4017801e0cd41e38ab718420b246eb80830d9e01dc0718460802708d41ca80090baa3f4c31a8053001f000c0128fd90026009c00787a3002e1d7c3e784e50d920a641c682a70481005e00b800f0f46009c0098009000612241ec86351fa600fc03f85ad1152175411c83950ca607ac34488ad143a271491d85bb23e2005401a4017802600b401b8009001e005c31a8fd30f463f64871867d114622140018489007e175403f8395004e16b40f58689115a28744a489c504720c942188401003247c457880350182481c1a6402d8012003c00b86351fa61e8c0018489007e175403f83950026009c2d681eb0d1222b451188df143a271411c8401004a47c44468035070a115c24291a1060600763d28b2a802f003c3d1802700263f6401286c90ebe1f3c37f84e505820a64106400f801e1d7c7ec86c9004e004c0018025032a053c16a823b18e6139c443888d002e439c24b8fb4802f003c3af8fd9004a009c00981950d920b54639888709ce000c045886f003a005c17690e31189007601380131fb2171c0ca40179fb2003c3af8013004e000c7208d0b01f213941ca803f1fa600dc3648025071a0a9c10b808b0482162414c8c8910763da4284808704e2042c01681b502d205cc1fd400f802e00741ca80250ec622340018fd90026009c00b803b0066171c244803f1fa61d8c004802524a6003c369837705fa1cfc02e85eb0646194c09081852152107c5078b1b171e2cdc3a989c51fa1003e00180130076009c1e98fd90066009400487630b8e48ac01e800f007e0d0c0a581df024e1cfc77a8fc0807b022414d886d0da6052c922403b9fb200cc3dc85c724561d8c0098003117e00ec42c809b0b0e195201dcfd9048e00cc2e387630026000c1888317092a12747da800f21ae1634074401d802e39040018027002e00743b1801300f100760048027002e00fc7e9801d112628246608a0f138a18b43b1801300061224012881311c6061401d8b1b166e3f443a9841e8077115c80e8a5516821764592401d8c5a005c01f8fd30ec6009c009800309120094789865914aa2d04592832503e20e2400e88131712115c05d401d8c5a005c01f8fd31e26009c32c8b4100262c940f8800309120c942208e411711005e004801d00fe17540138013000612247bb88ad143e27a41ca8d5d0cf600ec6d28016803b004c6ae8fd300ba00243f380270baa000c244814d115a194c50e8a1f138a27a401e801d072a00ec0f38016803b009c0098fd90012000c01285c7006648ac020801d0be249cc55e841c803b031c08b801d0da60a6c7c440418b8e00948498812807b07ac6ae81431eae2d243f98bea80772d245fc8bc717d61884596403596364a045c7402781ce3f4c00180131fb20ce419a8009004e0a0421083c3048e05542ea873f072a00d43508f48806b1e8c31a875f1279009e0738fd30006004c7ec8339066a0024244803b0baa00d401383950b8e00cc39f922b0f161b4c0848644806b2f7c5f08b89164a051c3d38457194a3712013cfd901ce3f4c001803b00260ce400485d5030e009c3d383b6804f061c05c89e5009e06640a140138ade17ec3b380250026221a00dcb3d170a4184581401380361d9c7ec8009004a009c2e3803300c2231492e86c915821cfc0098342804f27ec0138e1b000612244fd801b1fa600241ca8635043a00d410b8a091982283c02c8767004a0c9401e85bb13221ad4757403d8012000c244801b1fa60e5431a8bbf203e2e1201ac0091fa60e5431a802d843a0164507895500060394244891700a20c944dc4027872a3f644fd800309121d9c00480250d92009c36380f1005a085c7a480e5035a094c192812d180900b636490b11f5a20ec6b54027918a006e7ec89fb000603943b380090912009401f807f0baa27c409d8a1d12aa0944129832500a2085c00c86c9026a476c08d8f5b1a950066001848901ca002401f85d500fe04ec50e895504a2094c19280511446237c50d89d712920e5410780190b76183c4c886b9161900661928cb1178a2f1c5c28b0319060bdc22b8e11055e35fc16980aa802f11d45df4015864a0e1c6a2859f14f6374c50e8a1b1a8607344a489a50c7218dc053818909760c74489829d031a04da004cfd90006002400a87ef002e16c42e38395029e3a7c26c816d0256006473a8c410d4a1f0409d851d19f2286a00cc009002e053c26c85c71d3e04ac20083950b62) (ReplayFast.packedGroup 6 0x3c0068025003e32b41b491bf0e6a231427d83951eea477450e8a1f138a37344f480d10046182c8ec83d7173d008e3fb8b85173200c45e08e2b0c4611dc09981310b99007e006806300061ddc0068aff17022e648ec8a388037006400e801500362d1200ec9fb008a007a00dc0190036011400e801f8776003c00a80250ece08dc017401d80061ddc0068b8d17862c2c8e68a38803700344fd82f2801f00fc7e9801900ae013400a800d00061ddc02e8253001e39fa00cc009002b3f6400c83c9004a076c44680e10afa00dc13581d3002a008c1af814f0b7228b40234019801a005e03181ac802b00940708cad03a60c040a78f9c80270404092400f8092286a006cbbf1e8e2c1c00789fb001a0094583800f007e2e24001877708a23fac8c58a1d1b9a46fc054400f9fb200345838285001100365838a0d175e00341c88008801b2c1c01286808013376c001c00309120024007800d002e3f4c02e801317862c84110814911b5004e00a8019117e003401280131f0231a2009c01b001e0b4400d8015003222fc00480251f02004c5868aff0d7e0202009c00309120884009838900360c94007800901e6184c1b38955143a34346d6401b802a006445f800d000612240098325001e00240128bbf17ba2f7c59286bf1f022e7469c8b068033005c7e9805d001a003c00180090baa3f0c50e8dcd23e20d1400c8bdd1b3a0dc200cc0171fa60054004800f00ba3f0c50d8ce100263b2c50f89e9004a006432986690cb20e5400d860f1e9e0f3c015401b802e3f4c004800f002a01747e18a1b19c2004c12d8fd9143a25544a4800d0006122419291530fce13344c88041071216fc2de9223196203cc100836704320c7200cc0171fa6002402e860b1d7a2e8a00bc015001a000c2448013064a003c0048025007e01fc45d830f0baa0e547bb844d23e222dc50e89551b9a0d142dd8ee11f02099a006c0171fa6002403f8395001a0f145c285bb001e2e345c780d30006122424d8012802f00340078009004a224416583cd11423a5c446860520b21cd413240138026009400a88bf08323e0470d4015801a0b2a009c00d001e00240098b91171e2cdc0738fd30f4e37d2009c009001e004c073852c8027002400a8565002e082400940179fb23f4c02e910f00121754007800309122a3c3ef8dd70199005600780090a5900367ec800d08fe003c00480030032421400e8019002a015c01f8fd300ba002400686dd0c6a005c0078e5708fe000c244873b08ae006c5258335039d0066004800d002a005c00184890032015c00f873b09fa115c51283b517bd007e00c801d802a015c0c740198012003436e800f00063a3400b84fd001a1cec004800f1cae1b7423f800309120a4c22b8d49144a28746e691c0802b005400680090baa005c8f8873700322efc5cc8da513c6000c00686dd0012007411a85d508fe330409d4019801a005c36e8009003a08d48f88737002a0e542ea85d1001e395c001848900323f4c00f8335039e325405485cb004707ec0ad401f8b761cdc36e847f043a283c5088a09138a3734011899113d2276c16689771976324c6f484ff1d4a0c943df831900be02b45a34019801a1b74004801d046a0e542dd801723e21cdc00a85d5001e395c001848907b2039c00c8bdf16820c944c889a711f62b144ec89e712a62734166850124421eac22a8ea500e20a0a00cc0e7001a1b74004801d046a0e542dd91f1002a175400b85d1001e395c0018489086a2e8c59c8a45003100568f8800d0dba00248c980e70472000c24483870f4a00545e2401d8012175400b800f001a395c36e847f00061224118801f232601fc0738395247608e42dd832511b20074596401f801e003411880090baa000c21686ed002e003400f82571fa5007e004800f001a395c00b800309120f2c590843514622cac2e8807f01ce0e5458a85bb00330c940484017801e2f748b3800d00122fc400b8bf30f4a17545e180030912115c7e1860f012a287c5858b2913d20da45d087351b49005e004800f17e2003401f8fd30f5a2f0c0018489004a459c5ee8457203e48643078395082a2c2c2be8b44801b003c004800d0006122422b8fd3007e462c51188df143a37344aa807f23e23ddc1ca85d5004a03ec1928eb51b16350c1c3801717862f045e28bbf068a007c11186bf055e46fc5818ef91afe06c40768401082207a41d08f33220a343a00bc003091211fc0068fd301f60e1c0078457007e462c50f89e9143a25548f88ee1002e00242ea800f004a2f9c5858bdd237e375c932401780061224004800d1fa601fc1ca800f08ae00fc8c58a1b23e216ec07d8325143e27a42ea801513de078a00ac0e7001200fc007852d0f46002403f83950b76003c001848908ae00fc8c58a2311be28746e691f11eee17541ec80150ca622a42008485090e20b43578038801b000c244845708fe00b450e8a1b144625244aa8dcd19c2237c0068fd9002e00641928d81070e32c40d286530225006600486350006122422b800f004a2d1459e8b4104a646fc58a920716f2317200bc47f000600b450e800d1fb2002431a82a3001e011480a80170baa375c0134017800600240068635001e3f641518045202a063c23f8003005a28746e6800f001a3f6400486350c3e0a8c00b817d1785005e6e6800f0006))) (q (ReplayFast.packedGroup 5 0x2c45d8fd3001a0644244400d80ba000400187771e56286c02490bb1679002e2c18007800a001c0128e970011001e003800d000a06cc7e9800100ba003c126800503663f4c7ec800100061ddc0058a1b218201b42e38003009600440b5808e801f001c00281b31fa6000c3bb8feb168207f4456400d800a001c0d98fd300061ddc0068fc303fa14b2006c007000a06cc02e8fd2800f001c1ca800100061ddc0068489001e3f4c2ee824c801f001c0028025067a005a006c0070002001451d91af0c160014001802520b222847dc4007872a001c00280030eee22ec45f8fd316822f745df8be10092286c4fc4007800200140128bbf1f02184c5834001800228345cb400197322e74002800707721a340018777004a00040d988bb067a2b3465b839504d216ec59c8327001a32a45d0400d80061ddc59c8327000a06cc1ca85bb007e2e9445d88f508662c7428f8b9e8003001c00683a9001a172c001877700260002006c00500061ddc012800d0b963e0445f8ceb14060a8c59c400d97423f4c00280070772000c3bb80251d2e2e94501810316721fdc0248a1b1b59001e346800500061ddc01284890b960cf47c08fd3117e11744588a1b00922ce40098339023e280a002c005170a29b400640058036122401180030eee100c22780151cb6003c012800512c228741ee918b1c3209e42b487ef0baa09cc368806f0f410016011801b091200341c380030eee100c227800500321a24347800716063be4087801e800f006402c8fd31eee0034348868f0d12001400d848900061ddc227895500460e1c00a8e5b080625241a6809f11f2043427d8073000e2eac71589090f5e26aa00cc005003612240118387002a000c72d89550eee23e4075840312920d3406080191e560c6c51183d111be31340d48122800b008c002801b09120e1c0018777080625242278955002a396c1a6809f0042003400e8d571436288c46f82af004e44f42e885a90b7a1aec7cc402780361224011838700061ddc00684031aae288c46f8c4d035225244aa80151cb623e4075834d018200641e88122800b00144ab800c800b006c24480030eee001479580271439001602c8f771fa600147ec4027803612240118387002a000c72d89551b56085c4a4802b0eee100c22780191e560c6c511802711be00a2015c01b09120034011838700061ddc201844f0032005472d868d1aae28745118dd31292237c10b848505ea172c013c76d00061ddc1e8826f03ca3932011c015167a3d2c0064005801e000c002807e803f028470c401b9fb200540068fc9001e006c8f8401d88a23f3a00dc0030eee0c9c00d8019003a) (q (ReplayFast.packedGroup 3 0x40098017000e3f645df8001002600345834001800600040ff8bc2800700040028a29000500160008613000700040018b070c162c0a001c00304921c1c0048fd9000e0014012881305461dca001c707004a001400380030522002a001c7070006002400280071fb2000400788bb0c162c1c1518604801f00940028d03000d000e383800d021a000c005c009000e001459090590eda06e2001c009004a00140038fd90002000c3bb8e75109a06f4005873505ea12245e38bbf08ba16943bc400d8c260002005c025000a001c134884c801300140128e3f000f002c0038005001200bc47a8489001a3f4a005c007000a) (ReplayFast.packedGroup 0 0x60d80071fb2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1862888 : (runProg 6 (evenMask 217) (s1862888,get4 s1862888 0) p1862888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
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
  intro h44 h58 h59 h61 h63 h64 h100 h107 h112 h122 h125 h127
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1862888 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R u63 Z2817 63),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z878,Z3861,Z878,Z878⟩,⟨Z1481,Z4163,Z1481,Z1481⟩,(R Z2196 u59 59)⟩,⟨⟨(R u71 Z309 71),Z3085,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1022,Z3951,Z1022,Z1022⟩,Z1589,(R Z2377 u112 112)⟩,⟨⟨Z506,Z3412,Z506,Z506⟩,⟨Z1178,Z4021,Z1178,Z1178⟩,Z1763,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z688 7),Z3644,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1373,(R Z4090 u100 100),Z1373,Z1373⟩,(R u7 Z1978 7),Z2712⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2857 u127 127),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z907,Z3885,Z907,Z907⟩,Z1508,(R u44 Z2239 44)⟩,⟨⟨(R u1 Z373 1),Z3204,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1060 6),Z3967,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1628,(R (R (R Z2431 u107 107) u112 112) u127 127)⟩,⟨⟨(R Z575 u108 108),Z3496,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1214,(R Z4038 u107 107),Z1214,Z1214⟩,Z1860,Z2626⟩,⟨⟨(R u71 Z729 71),Z3725,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1389,(R Z4107 u100 100),Z1389,Z1389⟩,Z2023,(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z163,Z2892,Z163,Z163⟩,⟨Z945,Z3913,Z945,Z945⟩,Z1528,Z2304⟩,⟨⟨Z421,(R (R Z3311 u112 112) u127 127),Z421,Z421⟩,⟨(R u70 Z1100 70),Z3986,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1675 65),(R u57 Z2502 57)⟩,⟨⟨Z613,Z3546,Z613,Z613⟩,⟨(R u121 Z1260 121),(R Z4055 u112 112),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1901 u69 69),Z2653⟩,⟨⟨(R Z791 u112 112),Z3775,(R Z791 u112 112),(R Z791 u112 112)⟩,⟨Z1413,(R Z4125 u107 107),Z1413,Z1413⟩,(R u57 Z2081 57),Z2771⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z2928 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z979,Z3929,Z979,Z979⟩,(R u63 Z1550 63),Z2339⟩,⟨⟨Z463,Z3341,Z463,Z463⟩,⟨(R u71 Z1142 71),Z4002,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1724,Z2551⟩,⟨⟨(R u6 Z648 6),Z3593,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1322,Z4072,Z1322,Z1322⟩,(R u70 Z1944 70),Z2677⟩,⟨⟨(R u65 Z837 65),Z3823,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R Z1453 u61 61),(R Z4143 u112 112),(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2135,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z2823 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z886,Z3873,Z886,Z886⟩,Z1486,(R u44 Z2227 44)⟩,⟨⟨(R u71 Z313 71),(R Z3100 u122 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1034,(R Z3955 u100 100),Z1034,Z1034⟩,(R Z1611 u64 64),(R u63 Z2385 63)⟩,⟨⟨(R Z525 u107 107),Z3424,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1187,Z4025,Z1187,Z1187⟩,(R (R Z1794 u100 100) u107 107),Z2595⟩,⟨⟨(R u7 Z697 7),Z3661,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1377,(R Z4094 u112 112),Z1377,Z1377⟩,(R u71 Z1993 71),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2863,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z921,Z3897,Z921,Z921⟩,Z1512,(R u44 Z2243 44)⟩,⟨⟨(R u1 Z386 1),(R (R Z3209 u122 122) u125 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1071 6),Z3971,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1636,(R u44 Z2440 44)⟩,⟨⟨(R Z579 u108 108),Z3508,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1225 57),Z4042,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1874 u5 5),Z2641⟩,⟨⟨Z739,Z3739,Z739,Z739⟩,⟨Z1394,(R Z4111 u100 100),Z1394,Z1394⟩,Z2034,Z2756⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2898,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z3917,Z951,Z951⟩,Z1532,(R Z2323 u125 125)⟩,⟨⟨Z433,Z3317,Z433,Z433⟩,⟨Z1110,Z3990,Z1110,Z1110⟩,(R u65 Z1682 65),(R u121 Z2516 121)⟩,⟨⟨Z622,Z3566,Z622,Z622⟩,⟨Z1274,Z4059,Z1274,Z1274⟩,(R u6 Z1909 6),Z2657⟩,⟨⟨(R u1 Z804 1),Z3783,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1417,(R Z4129 u107 107),Z1417,Z1417⟩,(R u121 Z2098 121),Z2781⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z2938 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z990,Z3933,Z990,Z990⟩,Z1561,Z2343⟩,⟨⟨Z472,Z3373,Z472,Z472⟩,⟨(R u71 Z1150 71),Z4006,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1741 u100 100),(R Z2566 u58 58)⟩,⟨⟨(R u70 Z661 70),Z3610,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1347 u59 59),Z4077,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1950 70),Z2684⟩,⟨⟨Z850,Z3829,Z850,Z850⟩,⟨Z1459,Z4148,Z1459,Z1459⟩,Z2161,Z2801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2836,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,Z3877,Z895,Z895⟩,Z1492,(R u44 Z2231 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3158,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,(R Z3959 u107 107),Z1041,Z1041⟩,Z1616,(R u63 Z2392 63)⟩,⟨⟨Z529,Z3443,Z529,Z529⟩,⟨Z1198,Z4029,Z1198,Z1198⟩,Z1800,Z2610⟩,⟨⟨(R u7 Z706 7),Z3684,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1381,Z4098,Z1381,Z1381⟩,(R u71 Z2000 71),Z2736⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2881 u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z3905,Z928,Z928⟩,Z1517,Z2281⟩,⟨⟨(R u65 Z402 65),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1077 6),Z3975,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1640,Z2450⟩,⟨⟨Z590,Z3515,Z590,Z590⟩,⟨(R u57 Z1232 57),Z4046,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1883,Z2645⟩,⟨⟨Z758,Z3756,Z758,Z758⟩,⟨Z1404,Z4116,Z1404,Z1404⟩,Z2064,Z2760⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2906,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z956,Z3921,Z956,Z956⟩,(R u63 Z1538 63),(R Z2328 u125 125)⟩,⟨⟨Z443,Z3321,Z443,Z443⟩,⟨(R u7 Z1120 7),Z3994,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1696,(R u121 Z2525 121)⟩,⟨⟨(R Z631 u69 69),Z3572,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1294 u58 58),Z4064,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1918 6),Z2662⟩,⟨⟨(R u65 Z821 65),Z3789,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1421,Z4134,Z1421,Z1421⟩,Z2117,Z2785⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1000,Z3941,Z1000,Z1000⟩,Z1571,Z2351⟩,⟨⟨Z480,Z3380,Z480,Z480⟩,⟨(R u71 Z1156 71),Z4010,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1745 u100 100),Z2571⟩,⟨⟨(R u70 Z670 70),Z3616,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1355,Z4081,Z1355,Z1355⟩,(R u7 Z1962 7),(R Z2694 u100 100)⟩,⟨⟨Z860,Z3837,Z860,Z860⟩,⟨Z1466,Z4153,Z1466,Z1466⟩,(R Z2168 u122 122),Z2807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2845,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,Z3881,Z900,Z900⟩,Z1497,(R u44 Z2235 44)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3184 u58 58) u64 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),(R Z3963 u112 112),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1622,(R u63 Z2399 63)⟩,⟨⟨Z555,Z3472,Z555,Z555⟩,⟨Z1207,Z4034,Z1207,Z1207⟩,Z1812,(R Z2618 u59 59)⟩,⟨⟨(R u71 Z721 71),Z3701,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1385,(R (R Z4103 u100 100) u107 107),Z1385,Z1385⟩,Z2005,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2886,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z3909,Z935,Z935⟩,Z1522,(R Z2299 u61 61)⟩,⟨⟨(R u65 Z409 65),Z3301,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1093 70),Z3981,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1653 1),(R u57 Z2493 57)⟩,⟨⟨(R Z602 u5 5),Z3522,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1252 121),(R Z4051 u100 100),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1890,Z2649⟩,⟨⟨Z771,Z3763,Z771,Z771⟩,⟨Z1408,Z4120,Z1408,Z1408⟩,(R u57 Z2074 57),Z2765⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2910,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z973,Z3925,Z973,Z973⟩,(R u63 Z1543 63),Z2332⟩,⟨⟨Z454,Z3331,Z454,Z454⟩,⟨(R u7 Z1127 7),Z3998,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1710,(R u121 Z2532 121)⟩,⟨⟨(R u6 Z641 6),Z3579,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1318 u122 122),Z4068,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1935 70),Z2666⟩,⟨⟨(R u65 Z830 65),Z3805,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1428,Z4138,Z1428,Z1428⟩,Z2124,Z2790⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3050 u107 107) u127 127),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3946,Z1004,Z1004⟩,(R Z1584 u127 127),Z2363⟩,⟨⟨Z495,Z3386,Z495,Z495⟩,⟨Z1170,Z4017,Z1170,Z1170⟩,Z1751,Z2583⟩,⟨⟨(R u70 Z677 70),Z3632,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1369,Z4085,Z1369,Z1369⟩,(R u7 Z1971 7),(R Z2699 u100 100)⟩,⟨⟨Z872,Z3854,Z872,Z872⟩,⟨(R Z1477 u125 125),Z4158,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u44 Z2179 44),Z2812⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2819,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z880,Z3864,Z880,Z880⟩,⟨Z1482,Z4165,Z1482,Z1482⟩,(R u44 Z2224 44)⟩,⟨⟨(R u71 Z310 71),Z3087,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1025 u5 5),Z3952,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1595,(R Z2379 u112 112)⟩,⟨⟨Z512,Z3413,Z512,Z512⟩,⟨Z1181,(R Z4022 u107 107),Z1181,Z1181⟩,Z1768,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z691 7),Z3645,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1374,Z4091,Z1374,Z1374⟩,Z1979,Z2713⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2858 u127 127),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z913,Z3886,Z913,Z913⟩,Z1509,(R u44 Z2240 44)⟩,⟨⟨(R u1 Z376 1),(R (R Z3205 u122 122) u125 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1063 6),Z3968,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1629,(R (R (R Z2433 u107 107) u112 112) u127 127)⟩,⟨⟨(R Z576 u108 108),Z3498,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1216,Z4039,Z1216,Z1216⟩,Z1863,Z2627⟩,⟨⟨(R u71 Z730 71),Z3729,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1390,(R Z4108 u100 100),Z1390,Z1390⟩,Z2025,Z2753⟩⟩,⟨⟨⟨Z188,Z2894,Z188,Z188⟩,⟨Z947,Z3914,Z947,Z947⟩,Z1529,Z2306⟩,⟨⟨Z424,(R (R Z3313 u112 112) u127 127),Z424,Z424⟩,⟨(R u70 Z1102 70),Z3987,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1676 65),(R u57 Z2503 57)⟩,⟨⟨Z616,Z3550,Z616,Z616⟩,⟨(R u121 Z1261 121),Z4056,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1902 u69 69),Z2654⟩,⟨⟨Z792,Z3776,Z792,Z792⟩,⟨Z1414,(R Z4126 u107 107),Z1414,Z1414⟩,(R u57 Z2083 57),Z2776⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z981,Z3930,Z981,Z981⟩,(R u63 Z1552 63),Z2340⟩,⟨⟨Z466,Z3351,Z466,Z466⟩,⟨(R u71 Z1144 71),Z4003,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1725,(R Z2562 u58 58)⟩,⟨⟨(R u6 Z650 6),Z3596,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1344 u59 59),Z4073,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1946 70),Z2678⟩,⟨⟨Z840,Z3826,Z840,Z840⟩,⟨Z1455,(R Z4144 u112 112),Z1455,Z1455⟩,(R Z2142 u58 58),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z2824 63),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z889,Z3874,Z889,Z889⟩,Z1487,(R u44 Z2228 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3101 u108 108) u122 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,(R Z3956 u100 100),Z1035,Z1035⟩,(R Z1612 u64 64),Z2386⟩,⟨⟨(R Z526 u107 107),Z3425,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1190,Z4026,Z1190,Z1190⟩,(R Z1795 u100 100),Z2598⟩,⟨⟨(R u7 Z700 7),Z3663,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1378,Z4095,Z1378,Z1378⟩,(R u71 Z1994 71),Z2729⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2865,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z924,Z3901,Z924,Z924⟩,Z1513,(R u44 Z2247 44)⟩,⟨⟨Z391,(R u63 Z3231 63),Z391,Z391⟩,⟨(R u6 Z1073 6),Z3972,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1637,(R u44 Z2442 44)⟩,⟨⟨Z580,Z3509,Z580,Z580⟩,⟨(R u57 Z1226 57),Z4043,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1875 u5 5),Z2642⟩,⟨⟨Z745,Z3742,Z745,Z745⟩,⟨Z1400,(R Z4113 u107 107),Z1400,Z1400⟩,Z2040,Z2757⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2899,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z952,Z3918,Z952,Z952⟩,Z1533,(R Z2325 u125 125)⟩,⟨⟨Z437,Z3318,Z437,Z437⟩,⟨(R u7 Z1113 7),(R Z3991 u100 100),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1685 65),(R u121 Z2519 121)⟩,⟨⟨Z625,Z3568,Z625,Z625⟩,⟨(R Z1291 u58 58),Z4060,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1912 6),Z2658⟩,⟨⟨(R u1 Z806 1),Z3784,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1418,(R Z4130 u107 107),Z1418,Z1418⟩,(R u121 Z2100 121),Z2782⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z2942 121),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z993,Z3934,Z993,Z993⟩,Z1562,Z2345⟩,⟨⟨Z474,Z3375,Z474,Z474⟩,⟨(R u71 Z1152 71),Z4007,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1742 u100 100),(R Z2567 u58 58)⟩,⟨⟨(R u70 Z664 70),Z3613,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1348 u59 59),(R Z4078 u100 100),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1951 70),Z2686⟩,⟨⟨Z854,Z3830,Z854,Z854⟩,⟨Z1460,Z4149,Z1460,Z1460⟩,(R (R Z2164 u108 108) u122 122),Z2802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2838,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z896,Z3878,Z896,Z896⟩,Z1493,(R u44 Z2232 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,(R Z3960 u107 107),Z1043,Z1043⟩,Z1617,(R u63 Z2394 63)⟩,⟨⟨(R u44 Z531 44),Z3445,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1200,Z4030,Z1200,Z1200⟩,Z1803,Z2613⟩,⟨⟨(R u71 Z714 71),Z3689,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1382,Z4099,Z1382,Z1382⟩,(R u71 Z2002 71),Z2739⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2883 u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z3906,Z929,Z929⟩,Z1518,Z2283⟩,⟨⟨(R u65 Z403 65),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1086 70),Z3976,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1644 1),(R Z2459 u64 64)⟩,⟨⟨Z596,Z3517,Z596,Z596⟩,⟨(R u121 Z1246 121),Z4048,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1884,Z2646⟩,⟨⟨Z760,Z3757,Z760,Z760⟩,⟨Z1405,Z4117,Z1405,Z1405⟩,(R u57 Z2067 57),Z2761⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2907,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z962,Z3922,Z962,Z962⟩,Z1539,Z2329⟩,⟨⟨Z450,Z3323,Z450,Z450⟩,⟨(R u7 Z1122 7),(R Z3995 u107 107),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1701,(R u121 Z2528 121)⟩,⟨⟨Z633,Z3574,Z633,Z633⟩,⟨(R Z1295 u58 58),(R Z4065 u100 100),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1920 6),Z2663⟩,⟨⟨(R u65 Z824 65),Z3792,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1422,Z4135,Z1422,Z1422⟩,(R u44 Z2118 44),Z2786⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u121 Z3027 121),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1001,Z3943,Z1001,Z1001⟩,Z1572,Z2360⟩,⟨⟨Z484,Z3382,Z484,Z484⟩,⟨Z1158,Z4011,Z1158,Z1158⟩,Z1746,Z2573⟩,⟨⟨(R u70 Z673 70),Z3617,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1359,(R Z4082 u112 112),Z1359,Z1359⟩,(R u7 Z1965 7),(R Z2696 u100 100)⟩,⟨⟨Z863,Z3839,Z863,Z863⟩,⟨Z1468,Z4154,Z1468,Z1468⟩,(R (R Z2169 u108 108) u122 122),(R u63 Z2808 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2853 u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z3882,Z902,Z902⟩,Z1499,(R u44 Z2236 44)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3198,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),(R Z3964 u112 112),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1623,(R u63 Z2401 63)⟩,⟨⟨Z556,Z3488,Z556,Z556⟩,⟨Z1210,Z4035,Z1210,Z1210⟩,Z1822,(R Z2619 u59 59)⟩,⟨⟨(R u71 Z723 71),Z3710,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1386,(R Z4104 u100 100),Z1386,Z1386⟩,Z2011,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2887,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z3910,Z937,Z937⟩,Z1523,(R Z2300 u61 61)⟩,⟨⟨(R u65 Z411 65),Z3303,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1095 70),Z3982,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1659 1),(R u57 Z2496 57)⟩,⟨⟨Z607,Z3524,Z607,Z607⟩,⟨(R u121 Z1255 121),Z4052,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1892,Z2650⟩,⟨⟨Z777,Z3767,Z777,Z777⟩,⟨Z1410,Z4121,Z1410,Z1410⟩,(R u57 Z2076 57),Z2766⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2911,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z974,Z3926,Z974,Z974⟩,(R u63 Z1544 63),Z2333⟩,⟨⟨Z457,Z3333,Z457,Z457⟩,⟨(R u7 Z1129 7),(R Z3999 u112 112),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1715,Z2537⟩,⟨⟨(R u6 Z642 6),Z3581,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1319 u122 122),(R Z4069 u112 112),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1938 70),Z2667⟩,⟨⟨(R u65 Z832 65),Z3806,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1433,(R Z4140 u112 112),Z1433,Z1433⟩,Z2126,Z2791⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3052,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1006,Z3948,Z1006,Z1006⟩,(R Z1585 u127 127),Z2365⟩,⟨⟨Z496,Z3388,Z496,Z496⟩,⟨Z1172,Z4018,Z1172,Z1172⟩,Z1752,Z2586⟩,⟨⟨(R u70 Z679 70),Z3633,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1370,Z4086,Z1370,Z1370⟩,(R u7 Z1974 7),Z2700⟩,⟨⟨Z873,Z3858,Z873,Z873⟩,⟨(R Z1478 u125 125),Z4159,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2181,Z2813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u63 Z2820 63),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z3866,Z882,Z882⟩,Z1484,(R u44 Z2225 44)⟩,⟨⟨(R u71 Z311 71),Z3096,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1027 u5 5),Z3953,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1609 u64 64),(R Z2381 u112 112)⟩,⟨⟨(R Z522 u107 107),Z3415,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1184,Z4023,Z1184,Z1184⟩,Z1769,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z694 7),Z3651,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1375,(R Z4092 u107 107),Z1375,Z1375⟩,(R u71 Z1988 71),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2859,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z916,Z3895,Z916,Z916⟩,Z1510,(R u44 Z2241 44)⟩,⟨⟨(R u1 Z377 1),(R (R Z3206 u122 122) u125 125),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1067 6),Z3969,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1634,(R u44 Z2436 44)⟩,⟨⟨(R Z577 u108 108),Z3500,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1220 57),(R Z4040 u112 112),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1866,Z2629⟩,⟨⟨(R u71 Z732 71),Z3733,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1392,(R Z4109 u100 100),Z1392,Z1392⟩,Z2028,Z2754⟩⟩,⟨⟨⟨(R Z189 u100 100),Z2896,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z949,(R Z3915 u100 100),Z949,Z949⟩,Z1530,Z2311⟩,⟨⟨Z427,(R (R Z3314 u112 112) u127 127),Z427,Z427⟩,⟨(R u70 Z1103 70),Z3988,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1679 65),(R u57 Z2505 57)⟩,⟨⟨Z618,Z3563,Z618,Z618⟩,⟨Z1263,Z4057,Z1263,Z1263⟩,(R Z1903 u69 69),Z2655⟩,⟨⟨(R u1 Z795 1),Z3778,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1415,(R Z4127 u107 107),Z1415,Z1415⟩,Z2086,Z2778⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z2936 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z982,Z3931,Z982,Z982⟩,(R u63 Z1553 63),Z2341⟩,⟨⟨Z468,Z3353,Z468,Z468⟩,⟨(R u71 Z1146 71),Z4004,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1727,(R Z2563 u58 58)⟩,⟨⟨(R u6 Z651 6),Z3598,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1345 u59 59),Z4074,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1947 70),Z2680⟩,⟨⟨Z845,Z3827,Z845,Z845⟩,⟨Z1456,(R Z4145 u112 112),Z1456,Z1456⟩,Z2148,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2833,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z892,Z3875,Z892,Z892⟩,Z1488,(R u44 Z2229 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3102 u108 108) u122 122),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,Z3957,Z1037,Z1037⟩,(R Z1613 u64 64),(R u63 Z2388 63)⟩,⟨⟨Z527,Z3427,Z527,Z527⟩,⟨Z1191,Z4027,Z1191,Z1191⟩,(R (R Z1796 u100 100) u107 107),Z2606⟩,⟨⟨(R u7 Z701 7),Z3668,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1379,Z4096,Z1379,Z1379⟩,(R u71 Z1997 71),Z2730⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2872,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z3903,Z925,Z925⟩,Z1514,Z2276⟩,⟨⟨(R u65 Z396 65),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1074 6),Z3973,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1638,(R u44 Z2446 44)⟩,⟨⟨Z583,Z3510,Z583,Z583⟩,⟨(R u57 Z1229 57),Z4044,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1880,Z2643⟩,⟨⟨Z749,Z3746,Z749,Z749⟩,⟨Z1402,Z4114,Z1402,Z1402⟩,(R (R Z2059 u100 100) u112 112),Z2758⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2903,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z953,(R Z3919 u107 107),Z953,Z953⟩,Z1534,(R Z2326 u125 125)⟩,⟨⟨Z440,Z3319,Z440,Z440⟩,⟨(R u7 Z1116 7),(R Z3992 u100 100),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1687,(R u121 Z2522 121)⟩,⟨⟨(R Z627 u69 69),Z3569,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1292 u58 58),Z4061,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1914 6),Z2659⟩,⟨⟨(R u1 Z808 1),Z3786,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1419,(R Z4132 u112 112),Z1419,Z1419⟩,(R u121 Z2107 121),Z2783⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u121 Z2943 121),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z998,Z3936,Z998,Z998⟩,Z1563,Z2346⟩,⟨⟨Z477,Z3376,Z477,Z477⟩,⟨(R u71 Z1153 71),Z4008,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1743 u100 100),Z2568⟩,⟨⟨(R u70 Z667 70),Z3614,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1353,Z4079,Z1353,Z1353⟩,Z1952,Z2688⟩,⟨⟨Z856,Z3833,Z856,Z856⟩,⟨Z1462,Z4150,Z1462,Z1462⟩,(R (R Z2166 u108 108) u122 122),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2839,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,Z3879,Z897,Z897⟩,Z1494,(R u44 Z2233 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z3961,Z1045,Z1045⟩,Z1618,(R u63 Z2396 63)⟩,⟨⟨(R u44 Z534 44),Z3446,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1202,Z4032,Z1202,Z1202⟩,(R u44 Z1804 44),(R Z2615 u59 59)⟩,⟨⟨(R u71 Z717 71),Z3690,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1383,Z4100,Z1383,Z1383⟩,(R u71 Z2003 71),Z2742⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2884 u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z3907,Z931,Z931⟩,Z1519,Z2285⟩,⟨⟨(R u65 Z405 65),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z3979,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1647 1),Z2488⟩,⟨⟨Z599,Z3519,Z599,Z599⟩,⟨(R u121 Z1249 121),Z4049,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1886,Z2647⟩,⟨⟨Z761,Z3758,Z761,Z761⟩,⟨Z1406,Z4118,Z1406,Z1406⟩,(R u57 Z2070 57),Z2762⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2908,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z964,(R Z3923 u112 112),Z964,Z964⟩,Z1540,Z2330⟩,⟨⟨Z451,Z3327,Z451,Z451⟩,⟨(R u7 Z1124 7),(R Z3996 u107 107),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1705,(R u121 Z2529 121)⟩,⟨⟨(R u6 Z635 6),Z3575,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1312,Z4066,Z1312,Z1312⟩,(R u6 Z1923 6),Z2664⟩,⟨⟨(R u65 Z826 65),Z3801,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1423,Z4136,Z1423,Z1423⟩,(R u44 Z2119 44),Z2787⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u121 Z3029 121),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,Z3944,Z1002,Z1002⟩,(R Z1582 u127 127),Z2361⟩,⟨⟨Z490,Z3384,Z490,Z490⟩,⟨Z1163,Z4015,Z1163,Z1163⟩,Z1747,Z2579⟩,⟨⟨(R u70 Z674 70),Z3619,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1365,Z4083,Z1365,Z1365⟩,(R u7 Z1967 7),(R Z2697 u100 100)⟩,⟨⟨Z866,Z3840,Z866,Z866⟩,⟨Z1471,Z4155,Z1471,Z1471⟩,(R u44 Z2174 44),Z2810⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z2854 u127 127),Z35,Z35⟩,⟨Z903,Z3883,Z903,Z903⟩,Z1500,(R u44 Z2237 44)⟩,⟨⟨Z368,Z3199,Z368,Z368⟩,⟨(R Z1054 u69 69),Z3965,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1624,Z2404⟩,⟨⟨Z567,Z3491,Z567,Z567⟩,⟨Z1212,(R Z4036 u100 100),Z1212,Z1212⟩,Z1852,(R Z2620 u59 59)⟩,⟨⟨(R u71 Z726 71),Z3718,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1387,(R (R Z4105 u100 100) u112 112),Z1387,Z1387⟩,Z2017,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2889,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z939,Z3911,Z939,Z939⟩,Z1525,(R Z2302 u61 61)⟩,⟨⟨(R u65 Z412 65),Z3305,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1097 70),Z3984,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1670 65),(R u57 Z2497 57)⟩,⟨⟨Z610,Z3525,Z610,Z610⟩,⟨(R u121 Z1257 121),(R Z4053 u107 107),(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1895,Z2651⟩,⟨⟨(R Z787 u112 112),Z3769,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1411,(R Z4123 u107 107),Z1411,Z1411⟩,(R u57 Z2078 57),Z2767⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z2926 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z975,Z3927,Z975,Z975⟩,(R u63 Z1547 63),Z2335⟩,⟨⟨Z459,Z3335,Z459,Z459⟩,⟨(R u7 Z1130 7),(R Z4000 u112 112),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1716,Z2541⟩,⟨⟨(R u6 Z644 6),Z3589,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1320 u122 122),Z4070,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1940 70),Z2674⟩,⟨⟨(R u65 Z834 65),Z3816,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R Z1450 u61 61),(R Z4141 u112 112),(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u44 Z2128 44),Z2792⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1009,Z3949,Z1009,Z1009⟩,(R Z1586 u127 127),Z2372⟩,⟨⟨Z501,Z3390,Z501,Z501⟩,⟨Z1174,Z4019,Z1174,Z1174⟩,Z1754,(R Z2588 u122 122)⟩,⟨⟨Z682,Z3635,Z682,Z682⟩,⟨Z1371,Z4087,Z1371,Z1371⟩,(R u7 Z1976 7),Z2704⟩,⟨⟨Z875,Z3859,Z875,Z875⟩,⟨(R Z1479 u125 125),Z4160,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2183,(R u63 Z2814 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u63 Z2821 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z884,Z3868,Z884,Z884⟩,Z1485,(R u44 Z2226 44)⟩,⟨⟨(R u71 Z312 71),(R (R Z3099 u108 108) u122 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1032,Z3954,Z1032,Z1032⟩,(R Z1610 u64 64),Z2382⟩,⟨⟨(R Z524 u107 107),Z3417,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1186,(R Z4024 u112 112),Z1186,Z1186⟩,Z1784,Z2594⟩,⟨⟨(R u7 Z695 7),Z3654,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1376,Z4093,Z1376,Z1376⟩,(R u71 Z1991 71),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2862,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z919,Z3896,Z919,Z919⟩,Z1511,(R u44 Z2242 44)⟩,⟨⟨(R u1 Z379 1),(R (R Z3207 u122 122) u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),Z3970,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1635,Z2437⟩,⟨⟨(R Z578 u108 108),Z3501,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1223 57),Z4041,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1869,Z2630⟩,⟨⟨Z735,Z3735,Z735,Z735⟩,⟨Z1393,(R Z4110 u100 100),Z1393,Z1393⟩,Z2033,Z2755⟩⟩,⟨⟨⟨(R Z190 u100 100),Z2897,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z950,(R Z3916 u100 100),Z950,Z950⟩,Z1531,Z2317⟩,⟨⟨Z431,(R (R Z3315 u112 112) u127 127),Z431,Z431⟩,⟨Z1105,Z3989,Z1105,Z1105⟩,(R u65 Z1681 65),Z2511⟩,⟨⟨Z619,Z3564,Z619,Z619⟩,⟨Z1269,Z4058,Z1269,Z1269⟩,Z1905,Z2656⟩,⟨⟨(R u1 Z798 1),Z3780,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1416,(R Z4128 u107 107),Z1416,Z1416⟩,(R u121 Z2096 121),Z2780⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z2937 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z988,Z3932,Z988,Z988⟩,Z1555,Z2342⟩,⟨⟨Z469,Z3372,Z469,Z469⟩,⟨(R u71 Z1148 71),Z4005,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1736,(R Z2565 u58 58)⟩,⟨⟨(R u6 Z653 6),Z3603,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1346 u59 59),Z4075,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1949 70),Z2682⟩,⟨⟨Z847,Z3828,Z847,Z847⟩,⟨Z1457,Z4147,Z1457,Z1457⟩,Z2150,Z2800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2835,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,Z3876,Z894,Z894⟩,Z1490,(R u44 Z2230 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3104 u108 108) u122 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,Z3958,Z1039,Z1039⟩,Z1614,(R u63 Z2390 63)⟩,⟨⟨Z528,Z3441,Z528,Z528⟩,⟨Z1196,Z4028,Z1196,Z1196⟩,(R (R Z1797 u100 100) u107 107),Z2607⟩,⟨⟨(R u7 Z703 7),Z3670,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1380,Z4097,Z1380,Z1380⟩,(R u71 Z1999 71),Z2733⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2880 u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z3904,Z926,Z926⟩,Z1516,Z2280⟩,⟨⟨(R u65 Z399 65),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1076 6),Z3974,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1639,(R u44 Z2448 44)⟩,⟨⟨Z587,Z3512,Z587,Z587⟩,⟨(R u57 Z1231 57),Z4045,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1881,Z2644⟩,⟨⟨Z755,Z3749,Z755,Z755⟩,⟨Z1403,(R Z4115 u112 112),Z1403,Z1403⟩,(R (R Z2063 u100 100) u112 112),Z2759⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2904,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z955,(R Z3920 u107 107),Z955,Z955⟩,Z1535,(R Z2327 u125 125)⟩,⟨⟨Z442,Z3320,Z442,Z442⟩,⟨(R u7 Z1118 7),Z3993,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1693,(R u121 Z2523 121)⟩,⟨⟨(R Z628 u69 69),Z3570,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1293 u58 58),Z4063,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1915 6),Z2660⟩,⟨⟨(R u1 Z811 1),Z3787,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1420,Z4133,Z1420,Z1420⟩,(R u121 Z2109 121),Z2784⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z2944 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z999,Z3939,Z999,Z999⟩,Z1566,Z2348⟩,⟨⟨Z478,Z3378,Z478,Z478⟩,⟨(R u71 Z1155 71),Z4009,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1744,Z2570⟩,⟨⟨(R u70 Z668 70),Z3615,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1354,(R Z4080 u107 107),Z1354,Z1354⟩,Z1958,Z2691⟩,⟨⟨Z858,Z3835,Z858,Z858⟩,⟨Z1465,Z4151,Z1465,Z1465⟩,(R (R Z2167 u108 108) u122 122),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2844,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z3880,Z898,Z898⟩,Z1496,(R u44 Z2234 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,Z3962,Z1048,Z1048⟩,Z1620,(R u63 Z2398 63)⟩,⟨⟨(R u44 Z540 44),Z3469,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1204,Z4033,Z1204,Z1204⟩,(R u44 Z1810 44),(R Z2616 u59 59)⟩,⟨⟨(R u71 Z720 71),Z3696,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1384,(R Z4102 u100 100),Z1384,Z1384⟩,(R u71 Z2004 71),Z2745⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2885 u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z933,Z3908,Z933,Z933⟩,Z1520,(R Z2297 u61 61)⟩,⟨⟨(R u65 Z408 65),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1091 70),Z3980,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1650 1),(R u57 Z2490 57)⟩,⟨⟨(R Z601 u5 5),Z3521,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1251 121),Z4050,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1889,Z2648⟩,⟨⟨Z766,Z3762,Z766,Z766⟩,⟨Z1407,Z4119,Z1407,Z1407⟩,(R u57 Z2072 57),Z2764⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2909,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z966,(R Z3924 u112 112),Z966,Z966⟩,(R u63 Z1541 63),Z2331⟩,⟨⟨Z453,Z3328,Z453,Z453⟩,⟨(R u7 Z1126 7),Z3997,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1707,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z638 6),Z3577,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1317 u122 122),(R Z4067 u107 107),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1925 6),Z2665⟩,⟨⟨(R u65 Z828 65),Z3803,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1424,Z4137,Z1424,Z1424⟩,(R u44 Z2121 44),Z2788⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u121 Z3040 121),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z3945,Z1003,Z1003⟩,(R Z1583 u127 127),Z2362⟩,⟨⟨Z493,Z3385,Z493,Z493⟩,⟨Z1168,Z4016,Z1168,Z1168⟩,Z1749,Z2580⟩,⟨⟨(R u70 Z676 70),Z3620,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1366,Z4084,Z1366,Z1366⟩,(R u7 Z1968 7),(R Z2698 u100 100)⟩,⟨⟨Z868,Z3841,Z868,Z868⟩,⟨(R Z1476 u125 125),Z4156,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u44 Z2175 44),(R u63 Z2811 63)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2856 u127 127),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z3884,Z905,Z905⟩,Z1505,(R u44 Z2238 44)⟩,⟨⟨(R u1 Z370 1),Z3200,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1056 u69 69),Z3966,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1625,(R (R (R Z2429 u107 107) u112 112) u127 127)⟩,⟨⟨Z574,Z3495,Z574,Z574⟩,⟨Z1213,Z4037,Z1213,Z1213⟩,Z1858,Z2625⟩,⟨⟨(R u71 Z727 71),Z3719,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1388,(R Z4106 u100 100),Z1388,Z1388⟩,Z2019,(R Z2751 u125 125)⟩⟩,⟨⟨⟨Z161,Z2890,Z161,Z161⟩,⟨Z942,Z3912,Z942,Z942⟩,Z1526,Z2303⟩,⟨⟨Z417,Z3308,Z417,Z417⟩,⟨(R u70 Z1099 70),Z3985,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1673 65),(R u57 Z2499 57)⟩,⟨⟨Z612,Z3545,Z612,Z612⟩,⟨(R u121 Z1258 121),Z4054,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1900 u69 69),Z2652⟩,⟨⟨(R Z789 u112 112),Z3771,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨Z1412,(R (R Z4124 u107 107) u112 112),Z1412,Z1412⟩,(R u57 Z2080 57),Z2768⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z2927 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z977,Z3928,Z977,Z977⟩,(R u63 Z1549 63),Z2337⟩,⟨⟨Z460,Z3339,Z460,Z460⟩,⟨(R u71 Z1139 71),Z4001,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1718,Z2548⟩,⟨⟨(R u6 Z647 6),Z3591,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1321 u122 122),Z4071,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1941 70),Z2675⟩,⟨⟨(R u65 Z835 65),Z3817,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R Z1451 u61 61),(R Z4142 u112 112),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u44 Z2132 44),Z2793⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3083,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1013,Z3950,Z1013,Z1013⟩,Z1587,Z2374⟩,⟨⟨Z503,Z3408,Z503,Z503⟩,⟨Z1176,(R Z4020 u100 100),Z1176,Z1176⟩,Z1760,(R Z2589 u122 122)⟩,⟨⟨Z686,Z3641,Z686,Z686⟩,⟨Z1372,Z4088,Z1372,Z1372⟩,(R u7 Z1977 7),Z2707⟩,⟨⟨Z876,Z3860,Z876,Z876⟩,⟨(R Z1480 u125 125),Z4162,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2185,(R u63 Z2815 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1862888 ok1862888)
