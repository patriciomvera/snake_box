import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2186812 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136351522422836) (lf 155655) (lf 155655)) (lf 11879702697) (lf 123709622493337) (lf 3408153)) (node (node (lf 401425) (lf 138553498501216) (lf 401425) (lf 401425)) (lf 34638710399019) (lf 123710025162911) (lf 3359063)) (node (lf 50031738707987) (lf 17248526497) (lf 68727060930605) (lf 12080021509)) (node (lf 55528894308389) (lf 7449731147) (lf 1720444884832075870) (lf 12080783412))) (node (node (node (lf 1351813) (lf 116560715481146) (lf 1351813) (lf 1351813)) (lf 33538661834773) (lf 1810525) (lf 3162411)) (node (node (lf 10403111059) (lf 139654889193596) (lf 10403111059) (lf 10403111059)) (lf 1548349) (lf 53332690051105) (lf 3490145)) (node (lf 4093878293) (lf 55531042054213) (lf 69826438291535) (lf 1089636)) (node (lf 2751782949) (lf 53331750395977) (lf 17249067233) (lf 1187940))) (node (node (node (lf 630801) (lf 16107044936) (lf 630801) (lf 630801)) (lf 11437260579116744491030) (lf 123709890977997) (lf 3506487)) (node (lf 6641530511650192507012) (lf 12685058205) (lf 1603340847750348836) (lf 3539315)) (node (lf 2080595991) (lf 5436416071) (lf 1085498367919390896) (lf 12080701492)) (node (lf 4094009387) (lf 102157552558725185994768402) (lf 3260675) (lf 119856968712216))) (node (node (node (lf 385031) (lf 14362132566) (lf 385031) (lf 385031)) (lf 12416639157) (lf 9298167940976408625308) (lf 3227973)) (node (lf 7896026205551489900678) (lf 12819292335) (lf 8121000009) (lf 3539325)) (node (lf 53328528777241) (lf 14027432139) (lf 8523833435) (lf 1106020)) (node (lf 3154468903) (lf 1540282755446358086) (lf 3293453) (lf 11275108392)))) (node (node (node (node (lf 548899) (lf 12214403126) (lf 548899) (lf 548899)) (lf 16174686381) (lf 1117015867454554264) (lf 3195163)) (node (node (lf 1450129) (lf 16643981412) (lf 1450129) (lf 1450129)) (lf 32439015923739) (lf 140202699612375) (lf 3539287)) (node (lf 120409073885339) (lf 1153025970829394080) (lf 16980517101) (lf 12483338298)) (node (lf 98967322140804) (lf 14966989007) (lf 140754603065566) (lf 12483436602))) (node (node (node (lf 319495) (lf 12483067962) (lf 319495) (lf 319495)) (lf 11363446580124630417428) (lf 53332555816989) (lf 3309867)) (node (lf 46730922074131) (lf 68723570860077) (lf 1585320401323032608) (lf 3424615)) (node (lf 12684861595) (lf 13691822212) (lf 16175194319) (lf 16107217008)) (node (lf 792726454291169416) (lf 132505178595533) (lf 17249050865) (lf 16643981329))) (node (node (node (lf 630829) (lf 117661971955796) (lf 630829) (lf 630829)) (lf 855785096552431766) (lf 139103053766869) (lf 3359035)) (node (lf 47832446984211) (lf 9298010295745849426076) (lf 7584145509) (lf 3424633)) (node (lf 6375596055) (lf 1486230763086635074) (lf 679987) (lf 12483354682)) (node (lf 90673421238059478307651620) (lf 1531274456545771588) (lf 3416479) (lf 131951596797976))) (node (node (node (lf 9961593105864873607174) (lf 139652339056726) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16711622839) (lf 53332690001999) (lf 3162443)) (node (lf 31338296188951) (lf 17114325151) (lf 8121098281) (lf 3441023)) (node (lf 15100813469) (lf 14027432133) (lf 1711436586065690716) (lf 16107233392)) (node (lf 7449600047) (lf 1540282755446259734) (lf 3244303) (lf 138549740404776)))) (node (node (node (node (lf 9798992004) (lf 123157516910646) (lf 9798992004) (lf 9798992004)) (lf 3959857203) (lf 104576584825608357357961290) (lf 3178785)) (node (node (lf 1812111379) (lf 16643981414) (lf 1812111379) (lf 1812111379)) (lf 94905178124557991190806554) (lf 140202699579599) (lf 3490139)) (node (lf 837756402579759250) (lf 5570601027) (lf 16980484269) (lf 14228168788)) (node (lf 30239724216359) (lf 16040714443) (lf 140203706269886) (lf 14228267092))) (node (node (node (lf 1368199) (lf 138550948364346) (lf 1368199) (lf 1368199)) (lf 103366442524820) (lf 68725987057749) (lf 3391797)) (node (lf 46732801155093) (lf 11658617006051033448476) (lf 141302345490593) (lf 3309935)) (node (lf 12684861589) (lf 56630687899719) (lf 17114718415) (lf 16912523388)) (node (lf 1400875) (lf 6107603027) (lf 17249018081) (lf 17046839422))) (node (node (node (lf 1417373) (lf 14227914836) (lf 1417373) (lf 1417373)) (lf 66524279136309) (lf 123709890928845) (lf 3522875)) (node (lf 84023517546408279781031942) (lf 69823216705583) (lf 8121098343) (lf 3539321)) (node (lf 12819095707) (lf 1679437) (lf 17181909208) (lf 14228185172)) (node (lf 15906218155) (lf 121510599237781) (lf 3547567) (lf 98967321215016))) (node (node (node (lf 1433735) (lf 131956025983066) (lf 1433735) (lf 1433735)) (lf 16711622837) (lf 69825364451415) (lf 3178833)) (node (lf 10330428900450345598984) (lf 140200551866527) (lf 1941675) (lf 1089543)) (node (lf 2885984291) (lf 15906480325) (lf 141304224653533) (lf 16912539772)) (node (lf 16040468655) (lf 122060220711062) (lf 3178773) (lf 12080185396)))) (node (node (node (node (lf 303109) (lf 136351656640566) (lf 303109) (lf 303109)) (lf 3691405331) (lf 122060556427466) (lf 3195173)) (node (node (lf 5570224147) (lf 138554572243056) (lf 5570224147) (lf 5570224147)) (lf 104466222637210) (lf 9371954918371161194654) (lf 3318163)) (node (lf 4093878299) (lf 46734143692867) (lf 1957999) (lf 14630821978)) (node (lf 100617059377319) (lf 8781650092566125297862) (lf 141304358969569) (lf 14630920282))) (node (node (node (lf 684626317392527492) (lf 14630469704) (lf 684626317392527492) (lf 684626317392527492)) (lf 34638441930775) (lf 68725718556749) (lf 3522869)) (node (lf 117108257235091) (lf 16980091067) (lf 9445746396616225063072) (lf 3391859)) (node (lf 2214846491) (lf 13826056326) (lf 7584211025) (lf 10201653272)) (node (lf 12550791339) (lf 5839151171) (lf 3187075) (lf 102264782405656))) (node (node (node (lf 253969) (lf 139652204838996) (lf 253969) (lf 253969)) (lf 31339638497305) (lf 139103322218653) (lf 3277119)) (node (lf 118209782161559) (lf 12819325111) (lf 6912811049) (lf 3391869)) (node (lf 14966841503) (lf 5436448837) (lf 140754200232120) (lf 14630838362)) (node (lf 15906218149) (lf 118761551593620) (lf 3178765) (lf 116559507521576))) (node (node (node (lf 1695919) (lf 15033204832) (lf 1695919) (lf 1695919)) (lf 16711622825) (lf 123710025195727) (lf 3391829)) (node (lf 7969822190145161560200) (lf 12819243169) (lf 1941613) (lf 10200743941)) (node (lf 29139809902627) (lf 5436465223) (lf 140754468700348) (lf 10201735192)) (node (lf 16040583343) (lf 136904298930391) (lf 3162391) (lf 123157382692916))))) (node (node (node (node (node (lf 286727) (lf 138550545711156) (lf 286727) (lf 286727)) (lf 132503030849705) (lf 136903762026649) (lf 3424537)) (node (node (lf 663569) (lf 139653010145376) (lf 663569) (lf 663569)) (lf 34638710399003) (lf 140202833862863) (lf 3408215)) (node (lf 10404224882845128286226) (lf 855787295642878112) (lf 68726792429645) (lf 12080685108)) (node (lf 88255274378863047984037892) (lf 7449731143) (lf 1720444884832075838) (lf 12214255633))) (node (node (node (lf 1613957) (lf 117660227125306) (lf 1613957) (lf 1613957)) (lf 31339638464533) (lf 53332555817045) (lf 3195179)) (node (lf 84672462880915) (lf 33539064504365) (lf 1585320401457348688) (lf 3514795)) (node (lf 6241361941) (lf 55531042086981) (lf 69826438291503) (lf 835589)) (node (lf 3825541157) (lf 62128917192781) (lf 141304224751857) (lf 835601))) (node (node (node (lf 368645) (lf 16643981384) (lf 368645) (lf 368645)) (lf 104465954168998) (lf 139103322218715) (lf 3522871)) (node (lf 1237015) (lf 16980091061) (lf 7449927751) (lf 3252619)) (node (lf 4228112411) (lf 5436416069) (lf 9445818464107209818288) (lf 12214255623)) (node (lf 7315234859) (lf 1744981) (lf 3285391) (lf 123155503644696))) (node (node (node (lf 647175) (lf 131955757547606) (lf 647175) (lf 647175)) (lf 136901614297269) (lf 1826911) (lf 3162439)) (node (lf 1253401) (lf 12819292319) (lf 8120999977) (lf 3359103)) (node (lf 10625473221738958618640) (lf 13758980293) (lf 8523833403) (lf 835591)) (node (lf 4228243499) (lf 12617996332616565440534) (lf 3326221) (lf 11275124776)))) (node (node (node (node (lf 9518817198302440767492) (lf 116560447045686) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16174686377) (lf 1794139) (lf 3244315)) (node (node (lf 1712273) (lf 16912449636) (lf 1712273) (lf 1712273)) (lf 94905178124558541550665770) (lf 122610245099679) (lf 3359067)) (node (lf 102815008776339) (lf 1153025970560958624) (lf 16175177933) (lf 589829)) (node (lf 98967590576260) (lf 16040730831) (lf 140754603065534) (lf 589841))) (node (node (node (lf 581639) (lf 12483084346) (lf 581639) (lf 581639)) (lf 11363464594523139899412) (lf 68725718605909) (lf 3457325)) (node (lf 46732801122323) (lf 68723570860061) (lf 123710025212065) (lf 3195245)) (node (lf 14832345243) (lf 43435608825923) (lf 16175194287) (lf 16643981317)) (node (lf 828755251310133384) (lf 132506252353743) (lf 17249050849) (lf 16644186232))) (node (node (node (lf 9887797121271134814212) (lf 119860995244116) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1515577) (lf 121510733455517) (lf 3391803)) (node (lf 47832447049751) (lf 1564735) (lf 8121016421) (lf 3449251)) (node (lf 6375858207) (lf 13893214411) (lf 203417839091762) (lf 589831)) (node (lf 11879686315) (lf 1531274456545771540) (lf 3449251) (lf 136349643374616))) (node (node (node (lf 1302673) (lf 123159932829786) (lf 1302673) (lf 1302673)) (lf 136901614297257) (lf 69825498701911) (lf 3195211)) (node (lf 10330320810210796666888) (lf 105015911309487) (lf 7583899689) (lf 3473791)) (node (lf 15100813465) (lf 14832771277) (lf 1711436586065690684) (lf 16643981319)) (node (lf 11879702699) (lf 122060287959238) (lf 3260687) (lf 139649252048936)))) (node (node (node (node (lf 1089541) (lf 12214632502) (lf 1089541) (lf 1089541)) (lf 3557187603) (lf 104576584825608357357961242) (lf 3211553)) (node (node (lf 3422724115) (lf 16912449638) (lf 3422724115) (lf 3422724115)) (lf 105016045559963) (lf 140202699579551) (lf 3178845)) (node (lf 1286173) (lf 5033746499) (lf 139104396091597) (lf 14362001413)) (node (lf 56628540153895) (lf 14966972615) (lf 141304359002361) (lf 14362001425))) (node (node (node (lf 1630343) (lf 139650460008506) (lf 1630343) (lf 1630343)) (lf 101167217803412) (lf 53332555767837) (lf 3424565)) (node (lf 46732801187861) (lf 12685107381) (lf 123709890961617) (lf 3457393)) (node (lf 14832345237) (lf 56630687883331) (lf 17114718383) (lf 17046683653)) (node (lf 32438613270563) (lf 5704933443) (lf 17248952545) (lf 92369177608216))) (node (node (node (lf 1679517) (lf 131955623329876) (lf 1679517) (lf 1679517)) (lf 31339772715033) (lf 139103322218709) (lf 3277117)) (node (lf 100615582834835) (lf 69823216705567) (lf 7584145481) (lf 3187075)) (node (lf 14966579355) (lf 5436448843) (lf 17181909176) (lf 14362001415)) (node (lf 12685025453) (lf 119311307415701) (lf 3383707) (lf 100066832859176))) (node (node (node (lf 1695879) (lf 136354072559706) (lf 1695879) (lf 1695879)) (lf 136901614280873) (lf 69825364418639) (lf 3342673)) (node (lf 10330428900450345582600) (lf 12819341497) (lf 1958059) (lf 1106053)) (node (lf 2886000675) (lf 15906611405) (lf 139104127525053) (lf 17046683655)) (node (lf 12819226795) (lf 123709622509781) (lf 3195157) (lf 116560312827956)))) (node (node (node (node (lf 565253) (lf 138550679928886) (lf 565253) (lf 565253)) (lf 3959840803) (lf 122060556427418) (lf 3227941)) (node (node (lf 5570256915) (lf 139654083887216) (lf 5570256915) (lf 5570256915)) (lf 855787295844155546) (lf 9371954918370892693662) (lf 3375457)) (node (lf 6241361947) (lf 46734412128323) (lf 69826572574823) (lf 15033171973)) (node (lf 95668787273862) (lf 1712209) (lf 17249067257) (lf 15033171985))) (node (node (node (lf 756683911430455428) (lf 15033172040) (lf 756683911430455428) (lf 756683911430455428)) (lf 11437260579666835947558) (lf 68725718556701) (lf 3359031)) (node (lf 99516339626131) (lf 139100906021037) (lf 7315693637) (lf 3424627)) (node (lf 2214846487) (lf 14362927238) (lf 13577312605488510795824) (lf 11274616839)) (node (lf 102266259734699) (lf 5839151123) (lf 3195139) (lf 10201137176))) (node (node (node (lf 385041) (lf 119861129461846) (lf 385041) (lf 385041)) (lf 66524279119913) (lf 139103053717709) (lf 3350935)) (node (lf 118209782145171) (lf 12819325103) (lf 8121098341) (lf 3416479)) (node (lf 8191210140627843104918) (lf 7315529805) (lf 8523849851) (lf 15033171975)) (node (lf 15906349229) (lf 120960574849172) (lf 3195149) (lf 117659019165736))) (node (node (node (lf 927837191354318982) (lf 15033221216) (lf 927837191354318982) (lf 927837191354318982)) (lf 16711622809) (lf 140202833862875) (lf 3424597)) (node (lf 1269787) (lf 12685090993) (lf 68727060930661) (lf 10201636888)) (node (lf 55528894275619) (lf 6376005711) (lf 139104060407996) (lf 11274616849)) (node (lf 62125695672361) (lf 123709622509721) (lf 3211543) (lf 12080414772))))) (node (node (node (node (node (lf 548871) (lf 139650057355316) (lf 548871) (lf 548871)) (lf 16174686383) (lf 136904298930329) (lf 3490073)) (node (node (lf 1187977) (lf 835684) (lf 1187977) (lf 1187977)) (lf 33539064487963) (lf 140202833862815) (lf 3424599)) (node (lf 10404368998033204142098) (lf 1153025970829459632) (lf 68726792429613) (lf 12214255621)) (node (lf 99517413531813) (lf 7449862223) (lf 1720444884831944766) (lf 12215001142))) (node (node (node (lf 73735) (lf 119859250413626) (lf 73735) (lf 73735)) (lf 11363464596172608782372) (lf 53332555817037) (lf 3244331)) (node (lf 1220629) (lf 33539064504349) (lf 1585320401457348640) (lf 3375461)) (node (lf 85837127663781805736280084) (lf 97926681079912863791333380) (lf 13503521126143398363182) (lf 1089638)) (node (lf 89462576903014139050622984) (lf 62128917192777) (lf 17249050873) (lf 1187942))) (node (node (node (lf 368669) (lf 16912449608) (lf 368669) (lf 368669)) (lf 104465954168982) (lf 123709890977949) (lf 3178809)) (node (lf 30238247673875) (lf 16980091053) (lf 6912794663) (lf 3375481)) (node (lf 6375596059) (lf 44535120437257) (lf 1153054011731607728) (lf 12214919222)) (node (lf 7315234853) (lf 51132995624981) (lf 3293443) (lf 10201366552))) (node (node (node (lf 385055) (lf 136353804124246) (lf 385055) (lf 385055)) (lf 12416639145) (lf 53332690034775) (lf 3424585)) (node (lf 18143619768341) (lf 17114325175) (lf 6778593321) (lf 3383707)) (node (lf 10805829785) (lf 14832738507) (lf 8255135803) (lf 1106022)) (node (lf 7449468971) (lf 1540282755446358038) (lf 3162383) (lf 131952670539816)))) (node (node (node (node (lf 1204357) (lf 117659958689846) (lf 1204357) (lf 1204357)) (lf 8855234388183685070992) (lf 52233044189211) (lf 3277083)) (node (node (lf 1204243) (lf 17046683748) (lf 1204243) (lf 1204243)) (lf 94905178124558541550665754) (lf 140202699612367) (lf 3391835)) (node (lf 120409073901723) (lf 1153024871049330848) (lf 16175177901) (lf 1089608)) (node (lf 1368103) (lf 13893198023) (lf 140754602934462) (lf 1187912))) (node (node (node (lf 1122439) (lf 131953878499386) (lf 1122439) (lf 1122439)) (lf 11363464596172608667668) (lf 68725718605853) (lf 3178801)) (node (lf 29139004497941) (lf 68723570810925) (lf 123710025179297) (lf 3309933)) (node (lf 12684894365) (lf 47833655337027) (lf 140203907735759) (lf 16644087928)) (node (lf 828759099802173576) (lf 1008921229322190992) (lf 141303956250849) (lf 16912449553))) (node (node (node (lf 1679505) (lf 123159530176596) (lf 1679505) (lf 1679505)) (lf 31339772813353) (lf 139103053766861) (lf 3440955)) (node (lf 84022336846697872777953286) (lf 34638576148527) (lf 6913040457) (lf 3473785)) (node (lf 14966595743) (lf 14698520779) (lf 2039929) (lf 1105992)) (node (lf 11611234469) (lf 1531270608053633044) (lf 3482023) (lf 138548666662936))) (node (node (node (lf 1695889) (lf 14630551642) (lf 1695889) (lf 1695889)) (lf 136901614297241) (lf 69825498701903) (lf 3244363)) (node (lf 10330428900450345598996) (lf 140200551866551) (lf 8120770601) (lf 3506559)) (node (lf 8264866511433774596240) (lf 15906513101) (lf 1711436586065559612) (lf 16644104312)) (node (lf 11879702695) (lf 122060287959190) (lf 3293455) (lf 100067638165556)))) (node (node (node (node (lf 73733) (lf 12214648886) (lf 73733) (lf 73733)) (lf 3959873587) (lf 122610379350171) (lf 3277089)) (node (node (lf 5570207763) (lf 17046683750) (lf 5570207763) (lf 5570207763)) (lf 105015911211163) (lf 9371954918371161194702) (lf 3277149)) (node (lf 2214830107) (lf 5570617411) (lf 139104396091565) (lf 14362386518)) (node (lf 56628540137507) (lf 16040714439) (lf 17249067261) (lf 14362484822))) (node (node (node (lf 40134926082057) (lf 14227767368) (lf 40134926082057) (lf 40134926082057)) (lf 103366241058964) (lf 68725987057741) (lf 3473717)) (node (lf 83417800140907063963435012) (lf 12685107373) (lf 123709622460577) (lf 3482023)) (node (lf 14832607389) (lf 56630687948871) (lf 1144046262788145326) (lf 17046741118)) (node (lf 1342097980676988962) (lf 5704933395) (lf 9482770506747171700960) (lf 98966247473176))) (node (node (node (lf 1679533) (lf 136353669906516) (lf 1679533) (lf 1679533)) (lf 66524279136297) (lf 123709890928797) (lf 3309885)) (node (lf 118207768879251) (lf 69823216672799) (lf 8121016393) (lf 3219847)) (node (lf 12819095703) (lf 5167996997) (lf 140754200232120) (lf 14362402902)) (node (lf 15906250925) (lf 120960776315076) (lf 3178761) (lf 102265856147496))) (node (node (node (lf 1433759) (lf 138553095848026) (lf 1433759) (lf 1433759)) (lf 136901614280857) (lf 69825364418591) (lf 3162451)) (node (lf 6789122479188201341064) (lf 17248542909) (lf 1663147) (lf 1089553)) (node (lf 10699336765825203077155) (lf 8707854109071898132676) (lf 140754468831452) (lf 17046757502)) (node (lf 12819226791) (lf 136903762043093) (lf 3227925) (lf 117659824472116)))) (node (node (node (node (lf 1122437) (lf 139650191573046) (lf 1122437) (lf 1122437)) (lf 3959840787) (lf 120960977551514) (lf 3309861)) (node (node (lf 10134659219) (lf 138555109113976) (lf 10134659219) (lf 10134659219)) (lf 103366643761306) (lf 1843297) (lf 3408225)) (node (lf 2214830101) (lf 55531042021443) (lf 69826572574799) (lf 15033475168)) (node (lf 100067236438150) (lf 53331750412361) (lf 141304358904033) (lf 15033573472))) (node (node (node (lf 237585) (lf 819272) (lf 237585) (lf 237585)) (lf 11437260579666835947542) (lf 105180088500219139439820828) (lf 3408183)) (node (lf 117108525670547) (lf 139100906021021) (lf 7315693605) (lf 3473779)) (node (lf 4228128799) (lf 44535120453701) (lf 1153054011731837136) (lf 11275395112)) (node (lf 1417261) (lf 6107586627) (lf 3219847) (lf 116558433779736))) (node (node (node (lf 647185) (lf 123159664394326) (lf 647185) (lf 647185)) (lf 66524279119897) (lf 139103053717661) (lf 3547567)) (node (lf 118209782210711) (lf 12819325087) (lf 7584129097) (lf 3441021)) (node (lf 1318945) (lf 7315497029) (lf 8389615707) (lf 15033491552)) (node (lf 8707709976289488486564) (lf 990910679573102740) (lf 3244301) (lf 119858042454056))) (node (node (node (lf 139273) (lf 131956428636256) (lf 139273) (lf 139273)) (lf 136901614182553) (lf 123710025195679) (lf 3490133)) (node (lf 50031738724379) (lf 12685090977) (lf 62129722662957) (lf 11274616837)) (node (lf 29140078370853) (lf 7449747535) (lf 2089087) (lf 11275477032)) (node (lf 11216124826914795126800) (lf 136903762043033) (lf 3227927) (lf 12080431156))))) (node (node (node (node (node (lf 286739) (lf 102266795671606) (lf 286739) (lf 286739)) (lf 11879686313) (lf 1008925627905638552) (lf 3162395)) (node (node (lf 1319057) (lf 16107044964) (lf 1319057) (lf 1319057)) (lf 34638576115739) (lf 122610245099727) (lf 3490135)) (node (lf 102814874558611) (lf 1153025970829459616) (lf 13429734148748914294828) (lf 12214902838)) (node (lf 94569275629700) (lf 14027448523) (lf 14093884496544365527102) (lf 12482723857))) (node (node (node (lf 188423) (lf 123157785346106) (lf 188423) (lf 188423)) (lf 11363464596172608782356) (lf 68725987057755) (lf 3260715)) (node (lf 29138736029715) (lf 68723570860085) (lf 1585320401457250336) (lf 3457381)) (node (lf 10537361557) (lf 97926681115943859833552900) (lf 17114734831) (lf 16107044869)) (node (lf 6789194545579406164104) (lf 101553901283135817486237712) (lf 141304224686305) (lf 16107044881))) (node (node (node (lf 630813) (lf 17046683720) (lf 630813) (lf 630813)) (lf 101167352037526) (lf 121510733455565) (lf 3277113)) (node (lf 47832447000599) (lf 16980091037) (lf 1612349146650951718) (lf 3408249)) (node (lf 4228112407) (lf 12101424440460528091144) (lf 1153054011597390000) (lf 12482723847)) (node (lf 7315365933) (lf 51132995510293) (lf 3350935) (lf 10201382936))) (node (node (node (lf 647199) (lf 138552827412566) (lf 647199) (lf 647199)) (lf 12416639129) (lf 69825498701915) (lf 3457353)) (node (lf 31337759301653) (lf 17114325167) (lf 8121098313) (lf 3408255)) (node (lf 15100813471) (lf 15906480331) (lf 2072701) (lf 16107044871)) (node (lf 7449468967) (lf 1540278906820018198) (lf 3211535) (lf 136350717116456)))) (node (node (node (node (lf 1204359) (lf 119858981978166) (lf 1204359) (lf 1204359)) (lf 3691421747) (lf 51133398278171) (lf 3440925)) (node (node (lf 1543675923) (lf 16107044966) (lf 1543675923) (lf 1543675923)) (lf 94905178115550791936065562) (lf 140202699612319) (lf 3440987)) (node (lf 120409073868947) (lf 4765294659) (lf 16980484301) (lf 14227767301)) (node (lf 30239321546787) (lf 14966972619) (lf 1153061708313116862) (lf 14227767313))) (node (node (node (lf 1237127) (lf 136351925076026) (lf 1237127) (lf 1237127)) (lf 103366442524836) (lf 53332555767885) (lf 3375413)) (node (lf 46731190542357) (lf 68723570810909) (lf 123710025113761) (lf 3285391)) (node (lf 14832378013) (lf 47834058006599) (lf 140203907735727) (lf 16912449541)) (node (lf 828759099802157192) (lf 5839167571) (lf 17249018097) (lf 17046683665))) (node (node (node (lf 1417349) (lf 14227898452) (lf 1417349) (lf 1417349)) (lf 31339772813337) (lf 139103053766813) (lf 3506491)) (node (lf 84023517438318590189256710) (lf 69823216705591) (lf 6913040425) (lf 3506553)) (node (lf 10671579287) (lf 14698537163) (lf 25233924152) (lf 14227767303)) (node (lf 12684992683) (lf 1531274456545656852) (lf 3514795) (lf 139648178307096))) (node (node (node (lf 1302663) (lf 14630568026) (lf 1302663) (lf 1302663)) (lf 12416622761) (lf 69825498701855) (lf 3260747)) (node (lf 10330428896601853558792) (lf 140200551866543) (lf 1941707) (lf 3539327)) (node (lf 2617548835) (lf 14832738501) (lf 14020088513050138345532) (lf 16912449543)) (node (lf 12819243183) (lf 118761685827734) (lf 3326223) (lf 102266661453876)))) (node (node (node (node (lf 172037) (lf 131953610063926) (lf 172037) (lf 172037)) (lf 3691405347) (lf 122610245001371) (lf 3359011)) (node (node (lf 1812127763) (lf 136355548954736) (lf 1812127763) (lf 1812127763)) (lf 104466222637226) (lf 8265145767599913156766) (lf 3342685)) (node (lf 1946378261) (lf 1613893) (lf 1135039063399170220) (lf 14630469637)) (node (lf 56628540203047) (lf 16040845519) (lf 141304358969585) (lf 14630469649))) (node (node (node (lf 79791760533807327459983364) (lf 14362001480) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1499191) (lf 68725987057693) (lf 3506485)) (node (lf 83418980732527781374738436) (lf 12685107357) (lf 9445746397716005126304) (lf 3359091)) (node (lf 1302559) (lf 98531217785703672605851654) (lf 1974385) (lf 10200743943)) (node (lf 12550774955) (lf 6107619411) (lf 3162371) (lf 100065759117336))) (node (node (node (lf 918828892453732484) (lf 138552693194836) (lf 918828892453732484) (lf 918828892453732484)) (lf 66524279136281) (lf 139103322218701) (lf 3162431)) (node (lf 118208171548823) (lf 11732412989545260630046) (lf 8121016361) (lf 3375485)) (node (lf 14966579351) (lf 7315497035) (lf 16711876792) (lf 14630469639)) (node (lf 12684992677) (lf 120960776315028) (lf 3227913) (lf 11274879016))) (node (node (node (lf 1695903) (lf 139652607492186) (lf 1695903) (lf 1695903)) (lf 12416524441) (lf 123710025195735) (lf 3375445)) (node (lf 7969822186296669536392) (lf 12819308705) (lf 130857723052202) (lf 1187973)) (node (lf 1351717) (lf 5436465227) (lf 140754468831420) (lf 10200743953)) (node (lf 16040452263) (lf 119311441764505) (lf 3277077) (lf 119858847760436)))) (node (node (node (node (lf 1220741) (lf 12482838586) (lf 1220741) (lf 1220741)) (lf 1482805) (lf 122060489179290) (lf 3457321)) (node (node (lf 10403094675) (lf 139654620758136) (lf 10403094675) (lf 10403094675)) (lf 104466155389082) (lf 53332690051153) (lf 3440993)) (node (lf 4093911069) (lf 46734412161093) (lf 69826572574767) (lf 819205)) (node (lf 1384489) (lf 62128917192783) (lf 17249067249) (lf 819217))) (node (node (node (lf 368657) (lf 835656) (lf 368657) (lf 368657)) (lf 11437233557518980268054) (lf 123709890978005) (lf 3424567)) (node (lf 117110136283283) (lf 12685058221) (lf 59930162274341) (lf 3506547)) (node (lf 6375612447) (lf 40136939708425) (lf 1153054011731837104) (lf 12080021511)) (node (lf 3020251173) (lf 6107586579) (lf 3227907) (lf 117657945423896))) (node (node (node (lf 253959) (lf 14362116182) (lf 253959) (lf 253959)) (lf 11511308765289750265880) (lf 9298167940976811278492) (lf 3178821)) (node (lf 6715326495144419672198) (lf 17114325179) (lf 7584129065) (lf 3506557)) (node (lf 53328528793625) (lf 7315628109) (lf 8389615675) (lf 819207)) (node (lf 7449485359) (lf 1761367) (lf 3260685) (lf 123156577386536))) (node (node (node (lf 270353) (lf 136354475212896) (lf 270353) (lf 270353)) (lf 1531963) (lf 123710025162959) (lf 3539285)) (node (lf 50031738740763) (lf 12685025441) (lf 68727060930637) (lf 11275378728)) (node (lf 55528357437477) (lf 5302214727) (lf 69826438225983) (lf 12080021521)) (node (lf 11879702701) (lf 136904298930389) (lf 3277079) (lf 131953475846196))))))
set_option maxRecDepth 524288 in
private def p2186812 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x48c11345e180961a642f04a0b88120fb2504c4271095281e25a854686db14fc1b68544940b05341854a0387fa1552500c55b0ad516ee2dd800a8cc31b0c33049ff857215da342c6cb0d0a0f924fec55d084e15a236cc6db0db215aa4fdc4890b2127e642784cd106927de42984c9109d27d61db884a8cc71b4c33149f3842a0b3c1464129889215e420d841903b604a41b38056823f1b7434f8437023e15b24f8c45d08b6015a22bc45708b2015a4f7c469094e0de41f049ed86da0eb235cc6b90a9527ae1908838929b00c44a649e98a5e0bbc2c549e7803e008c1ec49e59042207c41288cd876223324a7c94f044d201e108820f100d278e1fa83d693c31db403d45e58da617924d5c54b13560f824efc01f00460f6a4eec069019a17ac35785fe93b7084411249d98b2616224ebc6dd0add27562cb8550933f156c4cf49d38ab615a233dc6cb0cf60f224e8c6cb0cf51e963d2878d099a1e82161c2c30469180e3658602939f16942a849a38b361632332c6cb0cc9047e08f84a48c87197432148fb89ea0a7a3c4c089010e0b2c3c489a306151e2604480870f111ace35a86b28cfb19f447d8226939b146c19889cb92ce16024e4c9ad0479271e2888676832f08f40cb823a8bd317a403446698da619a41a449c586260d224e1c0690bd61abc30a816293831a7c25449bf8b2a25e2350c6a30d4126f61db89a89377157c153856c8b93172436c49b992e215b24dbc9230d3926d6165858a936713cc14f49b1874a128a4d7c6e90c7f1b2c31f46a98d961aa2486c0b10d6f24341e546818d6e152a2e9c331074a0f8434085d30d36128a4d6c6870d4619024d5c6830db61ae2464c3af06620c841f088c90791252e4a586c88b9f08a431b85cf0cfa26824d4c0c707c926964d28226934f0ebc1e449a592c618ba4d1c2690f0909ce139855293430ebc1e54443888615e24cfc46b0b011e2616582cf06120ae43c4499d8496153a4cdc3b90b6d26661d983b511710cfe1f3833f01dd16ee36a85ba917722ec0344997815a089a4cac463083517662ec804a932709742a745b981620f2a2dbc5b90b6d264619883e0931f02c4113498d80d214942f686990d61262e36986688dc7156c2b686d70ba61b8c4584905858e24124c0c4eb1085137e4c0898b0fae137c41e498b89d613743f049819302221a4c4c5150a261e3427287a08a2b1c3426c87248a27261c28a85131182015c1638578930f15d42bb82c51181261612c803501e5260e43483f510b1260642084e50fc925fe4be883f09ca1f8a4bec4cd099e1f5a4bdc46710e5230622788c092f30b942c649778ab6254a333c6b50ccd25d6167895292e709ec2aa497191ea1b5a4b7c27b0aa525b629388d492d7174c371895292d311ac4a9896791be0f824b2c6cb0d09258e372868092c30ff42ab465980d20b5c2f586af0cb1242600c8017041e24224a2c5f90da618421bdc37b128924a600d8017125117be159822e8b8f01a42e385ee92bf0a9c14646798cf21b6c34e45498a920f322e5c633051a172c326495d821e0a7a4adc5210b0124fe289893e915722ac3194959915619ea4abc24b0aa5255616c824492a711ac2c249518b0223d434d422d8032005c00a80f3045a253e3188600929b07d403d494b8b961a7a461c8c30dc525262368947894e25161be8580928709c42aa46318db618c24a0c47707d924fe28a8056927b1b3c302c6a30c0924ee2e586c88c0f1b4c30343858b0a0e142c145e780d204142f386098daa182249cc62f0ba61b8c2c2493784160c2a498c01b002e24c249ac483126714c42c44931875e0f3230fc263048917362e6861e925f152c31786e50d6d24b6243834f083d24ae1348244925310c41e749278b36249613c855292471b6c36c492187f2247e2d88550923b23d4317491b87ea155248cc3f50aa1245e1fa8556922b166c489c2710aa5243e2cd85529217118c1f6463b8c76174c362854e8c73149c2c445d18ba218e2470c8e10dfa242c395890f0e45244613c820b0359243e13c85530b5e1c9c269870a9217242c391490d8b9219e2485c4cb0e3d242611489078c6217262e486c70a9d2416162805691ef23dc2a74903879a24062e7867c91ff08a447ec67d11f71a8c31b48f98db619e247bc6c511eb1b9437148f389120fc2478c5c3020923be213856c91db1694475c2690aa523a614586498ba61922473c21111cb006400b822891c709a42aa48e18e46136438548df8d0a1b2c37448dd84e2234e2d785528b7b01a42f385bd0c4606d2313c8d30c61170e30685c30c4e06d246dc5ad0aa1236610882a704490d9e1b2836691af0fd41f648d58b2e16221b3c3670ae9234e36d86c6832f032c064819691a3043c20d46a78b9a1a9a467c0c70479233619083c89197031c05883e5079623264618680918f17243188226918b02ac1e548c38ba619da460c44d00ad22fe15e850e8ebb1d7438e8010917b0cc441d48bb8bce176e02585bd0bb516de2db800a9173002c02585b70da61762288c6e50c75143e288850f00ad22de1a788b5891a1062459c2b3053122c61678582832f06540cb800b00d216ec36a85e6915f179c03448ad90f2132c43d48ab8b961b72454c8a5114f222444884c9112d2296452888509a2221a452c4cb09b6223a451c01f013e049c088806b00ad) (ReplayFast.packedGroup 6 0x20c0c083b1042217ac2f6854b0d1e24042e88413082226844ed80fd06a602c41518a4982c6291e2e28614948b0ec4517466f82c60d243378614925f06041d888690f261d4c42e842314861a74373874d0b0a203416982d104d227b412c892e948723e4520c3c9064220da51dc98110ee216c1d78a2f0dce1d34519c8eb101d28be1088680945b10bc515c323079119b61a485bf0cd9173e2c685ce93ff1fe43fb84650fe91d96426884b08ca21222e7c9810eca26244ff885510fe1f9c4448873105e219440083b1042228dc4178211084606043d4876b0eb228ec12582670f9602c42e749ff94661d944c4898113fe28b412582670a9e1b1c36286cf11f219d44b188f50d4216142c082d305a228bc1088a2b0fb61f741db8a34945718c447c8a41109628ac4244a41947e02c4114818110f2217c4368423134128fe39b87770f8627b43e047658eca227a516c989145a215443f87e70ed61ea44448873105e20041d88211146e28ea51ec61102c528ee10883b1084606042c282d305a224bc12c8a39947227b61d88423094612941bd85df0c2a058c08a811d08260f2c4e8868e925f1614497869f0d3a18cc33a89ed13b524be10884a502ba0c1c150892f13b528b64c48a2d14671f542718828945b28b451987df0fd21f843ec87d10fb61f7410883b709b628de2f586e889b7108c37f877d0b02146426d87e5146e28e62f5869e946f128c252839b02ba14f418382c7127d28d634086c69467096c518c4e30ff528b62a786c70d8a1b3c47c867512c623d435085850b020b4c1688a2f042228b43ed8a2b0fb928be3f987f90e7e1dfc3fb87f508460ec41f083cb094a104c1f28383023a024407288af0be602d2516c54f0d8e0844271885f10da28ae1db868094530edc1f24a27894a252421788ba93ff27fc374893b0a9e0956513825504b61fb2513c7d104a21f4a4ffc74d0b0a202c40688110fa61fb4409880f075e096c10881810846153c36386310cea08944f6c283082526262b18561104926064c0898910d611c442e498988ce11ac42d4981910621a423288768f73085411d477590fe109c43947718e5621fc3b587a9112e1f2c25284a302c2057c1cfc3a3073e22ea3b6c0c707d11d463a887ce8ed3220c21388768ecb223427187ea8ec305340434759903220bc3a6889e8eab00cc01783ee8ea31ee43a687b680db054c088406b80da01ac24d474d859e161229ac3970a6a1d2603a849a8933008400f8232892b126403b8494810b157c2ad88328077021401d474590f2109c436473190261b4c3f646c38de61b0c39885688e831cf422f83d48e7b0f6409983d48e73036c12247318ad60a9c3fc84270fed1bce2ae855f10491b9632d84270eb91b6e2af89bb0ad213ec3fd46d5854e157c27d86d3115615aa369c18111b11b2e119823103ae061a361c6c3104a15742b446c3904e109c41240118e520042360c7150d811afe38886be8d7b1c1c35e46bb8e621aea35cc72d0d711ad639a86b48d5f1c3435746ab8e061aaa351c6fb0d451a6639286988d231c84348468d8dfe1a32345c7090d15196e38c865a80f71bdc03d402d803a00b201dc01d007500e600e8038802b01f4012801480f71bcc03d400f801e01ea008c76900211b063aa80108d7f1d4400846bd8e8a004235dc77100211ae63b680108d6b1dd400846af8e9a0042355c74100211a8e39c80108d331d9400846918ec20042346c73d00211a2e3a480108cb71d64008407180e20042037c06f002100ce0198010806300c4008402d805a0042039c073002100be01780108097196c02540698d3201a2005c6990015177e35785de8b8b1abc2e245c18d5e1702337c6af0cdd16fe36185be8c371b0c30d45fd8d8617f22fac6c30be9175e36185d68d0f1b54355466b8daa19aa311c6d50c45186636a86188be71b542f943c18da60f0232bc6d30cad188636986208bf31b4c2fc45eb8d9617aa340c6db0d7119d636d868c8c971b6c325465d8dca1a020bac6e502e91946372868a8c57197432846178d461a42307c6a30d0d072635a81c88a971b042a545ed8d7e152a2f5c6bb0a95178e35e854a878319d41e041c98c5607220bac61702e90496307812480d317b403445df8bd601a2025c5e3009517762ee804a8b8b177c025400b8b8a002a2e0c5c1001516fe2df800a92eb16a44c445138b52144a484c56312e922c6274898083fb094448440cf804e033a040c08103f9058e03f8162816f005c05b43378ac622c20c1c0190305034601380d0819b009c066432780560cda192c01b064900de00d8326802b005401b43a781060e9a05ac017016917be2ad8582875b16944ff433b84e217ba045c08b13d90ce6019833a841b00cc19c403b805a00ea0b6c08b0759030600f80c0811302241064039805a00e2043c08702d9037e01780de81c300bc070419d806206720cdc03103350ca60118328831700840c541878042061a0c4c021031128961cb83890a890e2e29f838b0a8d288e12788ce944309e446946d98db2153a50fc83510a2133442746338d9618ca364c6cb0d92153a50ec853106a286e2698850931b284c4c646d98db21b1a50cc0a701d9142e285850d00ad285e28785768bcb17940344a15886e0abc2b64a1383d2079c11d4a1185aa283e2378584815b02b41578226941b)) (q (ReplayFast.packedGroup 6 0xd0e37486ed13a21a841e484a306861f5a334c7dd0fb2108c1d882110982296c2aa827b0cd1296e1fe8669879602c43d9465f88c6030c46b43bf877e16fa080c0c90cbe04042718668820319a4272810114b529761fa88e294b7246444e4a598f461d8c45d4a5789da20f252ac3f714a303641f64a4f82c612a2526c7e9113a29162768844948722444a287e2948303641224225854605f41124a2b84d220224ffc74d078d254628d8951136127963a689d991d61fb24e2c74d137f23ac408496b91be1602495c0b108460f2a3d0c8e310191e36167823c8d4b1b9c2c041018e1a1e3418940c9892a09fc08080c90cd3222c390837f8f420c4a064c49504fe04041e18981125e032433488751102200c44e872f10ce1fa445083b7128a06041bf46698cd21c5435246698cd224bc4b5892a93170b4c16888ba92d725ac3f3898989961f8a4b5c211076e19743628787128b096c2a7492b8e321e64189482592d61b121bfc6c70d8a1b3c318867512c623d435083e107ca0dfc2c247878e5a1eac18940c99302032438a88670d4b1e5418940c981921c643cc831310e90c9610a8a3681930324192466d880609b613685548193032440186698f021c0c18940c98192197e3f486ff0bc71df418944298496089a064c211076e24bc0648429114228dc4a9442984220edc34086e70b0a0d6207fc40312e503260c08211076e0f0c497865d0bda1a044d5869b0c5e183c30b86e7067a0f94470837f0192060410883b70826104425282830456276c072824d01fd0326470818104220edc214842511d6207412689a90192276c11480b7054611762fa85dc86ff051c19e802b05a216041c185df0bca17dc30a845d0826129407e837e88bb084421484250bb20a8c11589db011e096405b43e3859e0f1e475881a86ff0a0c0b1825913b50d6639a87b106250cf6041807f094d0c96440871d0f3a0c4e163845d08b6040e28789050aed04061f182cb020604044148825104e208c2328821084620ac464881e820304043b2837f06260c942b286690fb90c964ff832510b60ebc1ac432587620cf42328865064a1f6a189c3130aca197c43a437f90f2217c232886c862727fc108831310b621741d885e28627084416583af06fe119438b87570f2e1f7443a818106250dfe10882cb0eb6220438d879b0fbe28bc0c0863d0cba1a9433b862f06fe0f24172831d078d0406080856510da1f7443a865f0cd3138c439465f93b207e429882e90f32003c32d430f84b60c3a1acc7dd064a21ca19ec7df10fe1fe4192c25b04220c3e51a854e8203040442788790ff6217c4368211075e1a041d7821108461a0c34e83e109460de432e85ed0cee185c1e48411061e0cf41ac83250cd2197a080c2cb02021f6442588490fe60edc10886810c7a0b94405824d0476064c42841018202216c3fa885d076208442f1c4231482130632e867682030b2c1d781010e2e1d5c3cb87dd0fee21d40c08211062719742a586a50cee18bc1bf83c905ca0c74407824d1456063c321823a82030ebc26085e3100604043408215137e1fb2080c73f0e02108c1d786830d3a0f8425183790d4e19dc480865108261044080831306a619b42f646a787920c843f845e388460ebc1088a450bda24041d78a5089830ebc165875b11021c6c3cd87df0ff206041088a2f0c7a1a0c1f085ed0bc6152c48086170d4e17441bf841105ca0c4c1e3c811049a08ec0c78a2a86ff10842ba857909f20a8426083c70455040e1bf898102050dfe4c0892f06fe216442588490fe616141db8211146d0dfe497898106fe217c434885b10ba16141d8842314861b9a1bfc92f075e0dfc43b886d0e321e6443a85850dd22744163842113d60f221bfc3af06fe1fec44682110e8f28dc2c2437f875e1d1c40287f90e021cfc2c284230dd21b9c4e889650cea0f244d083e107ca1044191831d011e0dfa3a3c7470b0a220c52287ea8e8f08442e7c3af146d0f8e2e7858d130224ac081c827104220cc41488251046108c08188f913c9040e4108827104a0ec44c484230f0e1d1c341869d0dce0f841f284a3094a16142c08379027607a42ef860d0206104c34789d113c9040e09d8097022a040a07fc0fd01fe1a0c34e84a3094a0d4c1bb8163128a18441f1898b138924ae4978981125620143f987f90ff61c0439f87f70fea108c1d88a4d11f219d41e4841308220c8c18e810106fe0f8430786ed0b0a0a1c340437f86fe1a04336c21b0cd929363f987f90fea0ec4211877f0e7e1a0c34e86e707ca12942c2874d02760b4452687ec925f158c2b28876925708444c0892f10b2212442583b70d0224aa163c5750af20b1c287492b90960edc34186e707ca1d34061892b101524be1088981125e223442f886d076e1a0452749dd85a22772529c5fd0bd1293e373874d147723ac409492f930228ec1d8892f0fbe1fac2118a4f11f229461e483210fad293e3ef87db08461cec3bd83b10d061a7437383e5094a16143a6813b05a21f4c526c9ed04d2038c2038554949728dc3a6492f876226044978a45110628bc34186e707ca1d34061892b102128ae108822913b602cc05582a1054616fc2bc85dd084228aa522c3b10422108c52286830d3a0f9425184a511c204ec525824d04b2251420985eb0d1d251609d80fd0202058c4a280cc9497) (q (ReplayFast.packedGroup 6 0x22043ce871d00d50136002804d03ce1fa445081750f9a291444e80b104b2158c39787ad0ede08441e382270c5e18dc32488f512020f8c0bc817d13fe11bc23685cd115e0b4414581e50b0517363a885b90b6f0ecc1da85ba87c702c410882590816291444e83c7044e18dc302862f11ea19242b187ad0ede0f8c146828b0b0a160c0a281e508da22bc30485b7130a21122dbc14502c2128408283b511fd13f604b80d0878f0f1c0c0888a878f09640588211045218dc480862f11ea144415182a50ac61cbc3d6876f07c616142c1846f08da23ac40d823d0476284c062818f0bca22bc2f485bf0bb21d4418d436785a627720bac7e902ea096c44e824d078d05d620587e902ea25bc44e42878c7a1b9c11e85850186242a0bac54f0d8e18c4071872f0f5a1dbc14089db0e5e1eb42a786c70ac61dbc0718281042205d434042818a9e1b1c318822501fa1b3c35086c511ea158c0bc86a70b6e0b4c168857f010105d61d788670a9e1b1c318822501fa1b3c35086c511ea038c2b1872f0f5a1dbc108801505960b4c16782d10502020440d846d04ce036427e8249031a05d20f3c2870009077e1d78868834b26243f0408186ce058c51340158422153c3638631045202c4055822501fa239436786a10d8a23d436685cd0c96160c2c2846f08da077c27e85e5115e1754308862d0bb218243a88163020a12a414883a1074605cc00a80810349077e0ef81e503ce0694148810509da182c2eb80148f0f222427288428efb079445d44fd8a9e1b1c47c84fc8d4f153c36288f50b0a11b423785830d8e18c407e864b02f2006410886a70032084421786eb8e321a02353c37f0d4e0ecc34046a78b8216fc30685e9020a079414845e3879e297c19185d88b6f153c363863101fa1b1447a88f90b02160c237846d05a213f62f285e9115e17643a8831b0b7e0dfe1da80ab0d6d0c6e1d9831b07910dde108876b0f520ddc31785110c9208f4067809705190dde10880fd044e02ac3b587a9019e0ddc31e40cf847a284c52980ce86ef192c146810305150dc6150857886cf184430985e50ea20d661bd84a286871c5451a86fa850f0a1c4ba84de85130ebc1f242878dfe1df403540fd84220a940598226809b01342b188a106b22162026c005009a03f45264285829a0c2210ec00f0061086e1138117051907263048623036a0a3c094c091020903f607e81290f0e138c22489df06fd04a622489df0bc50136002804d10ae2284094846b1232219a094c8570fd204a44ff885704221ba431f891910ce23ac40d82cf047a03fc06387cc8253093412c881b0cda1f32026c27f009a1ec40368858809b013407e410383ca179a07ec7110f2201ae163844d089e040a026c21104fe11242bc857503b601b4026806b13c603f4451899480d711242bc82a10f2a01ac20d878901f6254c1a1828c80db11242bc857503b6277c09481c90262015c1b3841d013e01b20e4c44902ff0f6c080c371065103f60ed82a113be0fd44f183d50aaa029409883710496015c1138789127100164978101000a20143e887f30ff21fdc3fd84230762119c3bf873f0e021e6407e8585050e104c34789d10d4d03f610e821b08460ec437486e70dd61bb44e886750d420f24209841109460c741918321051203f414283770b6e19c42ec83a702fe13f40fd81c88f33108c1d887f101930c8426083c8800b001406484db90fe1f7c187c4e310f103260808005109a21ac1d8888101920c3c43c43438c561bba187c7df061e18dc48084db084216e41a144db8f3a1c74163430f83020c3c108822906ab02c41a1ca350f850c3e12582590aaa0ff43e1400584220404064892f000a1fac42c887707620d0c187889e8687216421183b10fd62234108818111fe28d43e7400582020324497834309b6001423383548ea310cc21785da8cdf096c112c211044900161a1825b0ea2153c36386c50d9e23d4350800506ab138c43640058b0a0b44169833d0cea23e41d88423050627b420883c907961294002806306aa02cc3374751868619a6271884e89b724bc26d885710ea227423386690b0a1d34141881b0f9a19ee1348a028cd3108c1d886e913a216e451a87cc89b724bc26d866908ce212c439867b10d91c660bc817d133119ee233821103021c6433d88ff14b519ee38c84670942296c0588a2f0c0219ea38cc46704221c6452d818104b202c41148637120227ac1e7471989420f1452d818104b208a431b86050cf7261441c4669842224bc3a6866910961c643cc8873101e09a42aa83fd058e1f0441c886d084209640588181064208a447e83ce8cd324bc2c282d105a619a442a876b0f520ec4211828313da210c34f89d107920c844444669925e161416882d3042209fc53183b1084619ec334828388460ec41088259016216e433b867f0ca217442098283044d19ee0c0875107fa23fc51f87bb0d3e0c8433d48ff84b223fa3a8c555049623fc471827b0ea123fe05888ff0b71298e3a68a6191d6202a26dc6e90422136c42a8873133b0ec42f544db89b626744364a5f87660ed42db4a5b8f8228d61fe8972933b139441c44db8dd2274426d884f0762108c2dc86698aa20ff43e244db8dce084434083b109ca20d21a1c2110fd21f643ee83b10846119c33487e706861f84233858505960ec451a899d09b5) (ReplayFast.packedGroup 6 0x23844dd8435054e15ac50a840b0bfe0b3c205896712b623ac40a496785a20b4c2ef88af0c1a280a1b0c36102d917fe16882cf05a60844236846b0942177c457822d0c1a17fc2ed81c3051e041427e8a1888eb11d4497c74f01fe1cda23ac40b0da218bc36e89bb086a1084153856b142a193416882d308ea259c1aa892f140603fc37c4a03937610d4153856b142a0b4c10885db038627fe147810501361972497c40b0e1e1ef449789ed946a21224b3c2d105a60844153846308da11ac45789670df228d438949eb90161ef445188488da31b7410888e512710cae36886dd12760cac2a787a886571b4436e86330dbe1a8436b88f50c9224ec4b28665054e084411382cf0a9e20641958437015a04743e584a513bb099c1e3432b8a9e0a9c4ed81790422089c112840b13ba108421a832a93bb1dac16882d304220a9c4dfc0af0393072445746d1937628542108435130a1b44319866512ca24ec195499987ae2152195c9850422239411285c50bee0a9c11380a50bb60b44169854f10aa1dac457846d07ae0f6c18b8843073a2654053803511720cac1a3499590aa02dc3e58095011e0fdc1f28864930b1ea44bac4ed0f151b46470864d137610d41538a1505a20b4c20582110da2000c3b5854f0d8e18c411288e98cde23a2368c40b12721744368864d054e15ac4dd8435084228542a78975130a26262828888930b1ba416882d30bb622bc4ad8a4292eb0b441698211054e118c23688af12cf176c0e1828f01f6106a49cc64d137610d450a82d105a6084415389db044a19bc0bc88e98bc223a4147479185a20b4c3c848b993b608940bc88b8925f11ac32682d105a6084423a83550bb608940e1862f051e258c08287b18776025c1f247918a9e1b1c31882250bb622bc23683548e8f138c3af466f8422089411385c50122183408243558dd21a7c3098355115d170e483866e88eb1ba434f860d0c0e177c308846d06ab0dec0b184a681a30844002827f010a034444187eb086226ec36e847504b609641aa889e88eb10c44dd86dd127618cc10882a704fe02142a78227113e02c41aac7cf146a21a41d785ea81a30844002827f010a03442e187df09b61e441aa82590f8628d442e83af08ea1d1a1aac211054e0d542c286e90dce18cc4b289230c96089c4dd828d01620f140a087c307ca28d442e435584220a9c0a28475051a2174326863306aa089a3c8c4db0fbe102c3d889570f361c6c10882a712161e442c1490b8a4621ea3d8c4db0fbe102c3d848e98c5206d23d8c75b0e361e6c3d8824d137d23162f586dc8f63084415386cd070a1e4637486e70c66248c32580fd044a26ec14684390f22181c2ec46cd84220a9c2ef85e50c1a1b344dd856b087210ec2ec8789844a070c474862e8d9b084436e86d70c6619243c8828c861f0c3c43f45c384220a9c21889bb0dae192447a828d0516160c2c281e50f4210c44dd86d711ea1614236846f0b060a9c10886490516079414686dd0c66274420589290baa170c3bd873b0bbe22bc3068105016608ac1e581710b6d170e4e885d50b0a11b423784630b0607944a98633081608442e1824d04b21b343bb87370f111b3636685d508161ec445187930f13177c457860d0f11228e1fe8a508f6328d43a945c38b0a11bc2c181e50c66102c4ed82250f2205e42e147a188da11bc1a281a50fcd1e660b88182868b102c1a24791842203f411380ab02090d1621889bb0dba18cc4e88211054e24a41a2825b0ed61ea445786090baa1e2608280b304560f2c322c1790b6d17561da88c4868b10c44dd86dd13a224a436f86a10dae23d449d863304220a9c2a789db01fa0894113876b0f5205e4055831a81a309fc0028085059e175406889be81d711cc4b3895a81a30b4416782d308160a9c21889bb0dba1b5c36f89d10c0618cc32488f50d421e443c4873b0dfa1dec2a68211015e179445785e90c8a18242fe825f016216e411583cf13420ed42db80d102e20a3c08281610fae12a41a280ea8f130b3c108822701621e243d947918f22096421889bb059e1e6447587b68f331b5c16782110f131e241d7865c8f2310c44dd86df0d421b5c47a86dd12ca18cc4e882d105a6084415388e513b603f4112822702f202ac05887908f2b1e5447187b68f2b28d43d047918f2211ac1d783e5067a009c18d47918f2228d43a9879306351e463bb873706351e2647586cd946a20322eac2d1059e0b4c165856704fe17543ef877b0e761f9c3e9843113761b7436b86df127623d4350854f1326092c3d983e30c5b11ac52087da8bab0b44169840b0baa1c6c3cd887f04b6153c12d8211054e1b1c49186310c9626ec2b5866f13b603f4113835f02f202ac2ec86070c4204142ebc1b5051d175616882cf05a60b2c2b3827f086226ec36b86df11ea1a841ac824b04b609643b587a910321f2c1e383e3894a1604251815d06fa0c1c18585e503a61844164811302c50f1e165846b148221921acc43113761b7c35086d711ea1b7449d863313a20b441698211054e276c07e822511ca089c0bc80ab0a9e1dac3d4831b809a02be2368358809b179418d88ae800b001402680ae86e30e7c25141e788420dc2057c1e7100502a62f288af0ea202a42db86b6815302bc054831b8bb20c6c2dd41e78f021c0c035417588d60a22026c005009a)))) (q (q (ReplayFast.packedGroup 6 0x26ec2b5843508ba153c48c87e688bb084436386c50c62192c47a89db0516160c0e2877c845b0844153827f010a1174116824b049a096c12c87b10b0a1ba437386ed0c66259432586a1051a0a2c491840b04220a9c13f8085137628542b5843503860c5449785550806251c19e86f90f110c5620588190e561dac3d487cb0bba17142fa860d11d20c5443248e98f562954520848b090e0b844f047b188d611d44a3855488eb206423a87ca845b11742058211054e086c0fe88f10436084415389bb0ad610d429c822d0b0a1ba437386ed0c66192c35088e513b60a341458179067a1c162f08704845b26ec2108211054e11ac11688e10f621e0c3c983f513c60a1c05288c68f6311bc153856b0a7226ec21a821b0422171c2e28001004e1d0c306823d020a18f4325828c845b26ec250846b08c6108410882a7045a1ec403e879314aa278c46b8777014a030c4a780f08f6326ec250846b08de118c153856b0a7210d410d82110b8e17140008027004a1d4c3068a55020a1cdc14680f10c06193210dc211054e086a0fec40b04220a9c47488f10816084415389bb0ad610d429c898503fa259a382c66f0c5225220fec7b10e5607f438248e98816084415388e911e31b7436b86330c9223d44ed8225044e0a3414585830b0a05e404881e508de23c2474c40b04220a9c4dd856b086a14e44c288e912cf161437486e70c66192c47289db051a0a2c2ec81790cde18844a4c065036923a64dd82a708c611ac25087b1045b08b43898a550df11ec61a085c70a9e1daa22ec4a708ba093453047898bb217142ee86070bee0c563d880b7020a08ac0a0817907d20f9418a85be8437285436e86d70c66192410d445d8e9e1e3c387840b04220a9c22e85fb0bf2161437486e70c0618cc491864b13760a3421a866f028204e40788035106917ee50a88ab015917e6236846f04220a9c2e386dd0dae18cc32488f5044e0a341458583014e040a2e3c46d08de084415389bb0ad610d429c85db0bc222bc35685c70b061ba437386330c9619bc14645c784220a9c0f2851f0516141c32686330da514e6108878888bb1e3c3878211054e14e423589530dd21b9c31989651246089411389bb142a23a421a845d016d14e64f687bc894f1e3c387840b10aa096c2a7834184220a9c36386c5124618c432588f5137628541468585086a11bc33741c981a209fc0028085059e07243e9834111d61f9a1c1c6df0d4212921b3c171037e06d21a0c40b06f6092c12e87d9059e1f4c3d987950e761dec16882d30596159c13f83790dba1b5c36f896511ea1a842c083e3086a10dc52087db019b0d044a4838302c60fa41f08611077617e4066434185a20b3c16985df0b8e18543398163094e14e41d3834107d20f8404c836686f31f643e987b30f2a1cec37e877b04220a9c4dd8a150ad610d44c485810dd21bb431989650d4229043ed83790be6176c0e2896686f317ec30988af02c60de24c4ca150fa61ecc3ca873b0dfa1dec52087db06aa176c28287e086ab17ec1aa88af12ca0e0c1f483e1013203323cac46308d629543ed437b8e761bf43bd82d105a60844153837b0a9e1b1c36286cf124618c432588f50c0a26ec50a856b13b6089c21a81c5014e17fc2ed85c50bb217842c088af0c1a1884356851d020a141c147817b03690dee39d86fd0ef60a9c2a786c70d8a1b3c491863111ea1a844dd8a150ad6276c21a81c506f50726068827f000a02140e489570f29259e11580b711d3023c1dd83e486f7176c1bd88ae86f3129c4f78379077603341f44795800a09fc04280d10392096c42a82cf103209643e584750f521dac395824b05a20b4c1658211054e159c327863312ca1bbc36b86df11ea1a841f18421086a10dc3ca46ef84fe0214125825b04b2215432789650c660b3c40c87cb08ea0b441698211054e26ec50a8421086a23a434d88f50dde1602474c25904b61ea43b5872b0f2b068c42187950be6176c4ca817d04551e5630988af02c60e7425341a384b6266405281a304551bbe13f8085054e15ac4dd8435142a215432789650c660b3c40c87cb08ea1ea43b5872b05a20b4c16582111482219444481810a0a08ac2ed85c5115e17dc1c180b7011e0fa2327c2cf10321f2c23a87a90ed61cac16882d3054e1b7408f8355137615ac21a89890bb511d6231846b14aa21920e4c32b059e0724475878283930b3c2058475039218ac47587428c570a9c1088633044e02b44ed8179044a239416882d30c561b5c36f864911ea1a8447482d105a608441538435137d18ae15382110c6602b4369822513b6239416882d3137615ac21a866f0bb217842f286ad08da193c147862b0dde160428e85068c9f18cc47280ad086a176431081790369072631982a70422089c167840b0c9e1b7c350892f039210dc08e84a508c611ac4f58795128f0fd420187be8393193c36f86a10dae23d43248633044a084447282d105a607241bdc46d015e0dec21a8a49094d0726153863313b605e41088227044a0722327c2a70c66276c0bc8211044e089447282d105a626ec50a84350cde17642ed85c50c42184c2fb8163016e00042f2846d036a0a3c327862b0d421bbc4a344758816193436e86e913761084368862f0c6e258c302847512ce00ac01380250e9e03bc07880a50942278c1f4875292cf) (q (ReplayFast.packedGroup 6 0x10ac2dd426d84fe0214188880f10e61f042e38469081a09b22ddc971137512ee015825904b6093401b827f000a021425d886b102221fc3e1866d08d2213421589bb0dae23d44e244bb8056096412d824d049600dc13f8005010a12ec1e187b10b7624bc2e3842713761b7c35086d711ea0b4416982cb0ace09fc19e83e28b8f203c33687c08b7700ac125824d04b60964002803709761ec416882d3059609fc04285670eea1dac3d489bb0dae1b7c47a86a107c512ee16882d3059609fc042856706a610344dd86dd0dae1b7c47a86a10976119c2dd878f0e9e0f8a2ddc211133912ee3ab8797101e1f041f184698cf62602206c43114110d4e108885510e61dd41d881a1918a26ea015c03704220014153827f010a00ac3ef87dd084e119c18889bb059e1b7436f87d30c66259449d86a1044e153c3f38269133a1f6433685550f660fd425287db01ca28a2015c03704220014153827f010a00ac43581a106a618bc2e8864911ea1b841468585081a26ea1a9c6d310f10d1e48c8980861f1b1c362864b11ea0a34206858483430b3c40888eb061d00ae01b827f000a0214015821b06221c5c3ab87970682153c43981a10c5e174447a86e10b8e16120d0c3110f2e1d5c38b821b03420844153827f13b608940bc80ff0f8217e42c286e71246192c36189bb051a0a2c1af870480570b3c1a3802b0ba21b844dd8427146500ae0d0834705a20b3c1698211054e23944ed8225044e05e4234842708ce26ec36e86d70dbe259432888f50d4212ec2fd80a708ce0cf4252835301ca00ac3a183e914ba1d4a25dc9bb0dbe1a8436b88f5078624bc08ec33d015e12942f2811d147911a616787570f2e203c368866d0c561f021a3c2d1059e0b4c1658211054e159c13f8317084e26ec36e86d70dbe18cc49d865111ea1a8447289db044a089c0bc854f0ed61ea41a3839d8bf6029c1a9c467015e128c45785db0b760d4c1de8410868f20643d4876b08ce1f2c13383e2862f21cc2e487970e2e241c36489388343084415381a106221c5c3ab8797109610c44dd86d70c9223d414585830b0a0e140f2846f0d990c46213846704db26ec4b88584839310c44dd86dd0dae24ec47a854f12f616120d0c2cf028e298410882a7086226ec36e863311ca276c07e8225044e05e44ce80ab086226ec36f86a10dae23d436e89d105a20b4c3ab87970635051e1ac884b10aa034621382cc806f03440e487eb10b200dc094c24d04b6096440e889f0cda1f3a01bc0d1039221643f587af0e66220c2058211000a0a9c13f8085006e086c0d0889f028e18bc31b85d10a22192430286e1051a0a2c4dd856b038610d42e2860d028208f440e866d0f9e211c01a80f101de057c09441418282025c082414790b2068444f827f010a086c3d7873304220a9c4ed8225044e05e418886dd0dae1b7c31f86490d420a34145826d028e1c12136c09110b21f3c05b840304da17c440e8607047a05040824311854e084411380a504fe021410d87af0ee61ccc4dd8421086a278c1eb83db10d2100c18b87cf108e029c01a88b907720cb433282250bc218a44ed817904220a3414589490cdd068648381a1059b17244dd41a1854e0844113822504fe021410d87af0e6610d436485dd0c9a17d4146854f108e19bc04886cf028204e405b8605006a03c201bc0d1039221643f588830816084400282a704fe021429c889f006e1b7436b86df0c6618fc32486a113b6089c07f87cf028e17ec0d04147886a051a0d0c2110c661fac4ed8179044a1ebc39985e70bc20a3c314822c828f211c1d084a901ca0684475823f103900de42c87eb0a72227c20582a704fe02144dd8a150ad610d434986350c5e18dc33389630c0a00dc282888c806f21643d787730e66176c2ee866101fe1f3c2a88983108e00d40a38037059a23ac40e403788d222bc197834707c212ec1888036828f051c09e80f0868f0e74197834688d3052c23488ae8d2710843d787730e6608444ed8225044e05e42f080a50c52278c1eb83db10d2100c18b87cf108e029c01a88b907720cb411685e7051e1996326866512ca0d1c24f83e08bcf050c337453989da211a116c1e303690726068840b04fe001404281c90fbe213411686930f361c6c3ad8211054e14e436e86d70c66192447a8227051a160c2c28385022e024448581450bcd14e610882a7137615ac1af8539087a046c091828d044e18cc326422d909a08b4349c25b04b221fc07f87c2845b0b3c40882d3045a23ac43f443d887a171434a422d8b920a9c3cd871b042226ec2b586c90c9a08b40918907044d08b61af8211054e10f434986970c0e012c11281c313fe18ba0e4c0d10816084400282a704fe02140e4822d0fb21dec37e86f904961e242c286e90dce18cc491864b137628542b5828d051610d40e185dd0bea186c25e87e70f2a1ecc12788eb0fa51e562018554897b09740e18795016e08ac0b884bc8f2b001c048822b097b12f40c14789849611ac3ed877d12361f9a3bec25504ba1e543d946f98dfa1dec10882a704361be42c286e90dce18cc491864b13b6089c4dd828d051606fc0b88091086a17842e286290c1a252408246f984361cec3bd8211054e11bc23686f90dba1b5c319864911ea089c146828b0b06024408146f988d61f6c236846f04361cec37e877b054e) (ReplayFast.packedGroup 6 0x6c054858505a60b440d987e90ef61bf439d87e70fb209744c980b10b521b1c36787e50c621a8407e822709460a8c1cf41b38ac6161416882d304b2049442b870f0f1e1d3c42a8993006e16a436386cf10a618c435080ef06e1049612c85630b0a0b441698581042202c40418125113a1cac3b585a9112e1474292860906360a8c0be822511fe18bc1da85b70c9206cc147804502090c6e3b5872b04b202c404180e30ee21a7c4e886330b9a05e4114412584b202c404185631326009436786a1015d02a630980a90bf103be10882a5132d02a612c840b0ac602c404180a90b06018444e80ed8b52225c20582590162020c2e1806181620964236846f0ac608444c980250d8e018431886a70451020e041807f00fa12a407986030d3d02a616880b104b211b42378211004a1cac3b585250152274431985b90c8a08a2054c46d08de0b44012876b0bd217f4058825908d608dc05482a502c203f4092863709fa181407640a988c611bc23682d1004a1cac3b5846b10ca1a7c058825901521804058825901c6282c06180ef006a210a054c563042223e431885d5044a08a40bc831a804b02c412c8211132600dc36386cf11f218c430288e7045205e40548027004a03ba00dc0050036184e3f487e70bf71f5c27385a90fc9064616582670c59006e002801b032217e642b88550b5213a442941918bf21ea40c8833c8bf3158c2c080cb0bcf22742d488970b87146c44840cb8ac6161416882d304b600dc02489450d8e1b3c31886a111ce020425284a30ede058c2d486130ece0e8c2ed401b803619a442a401b8ac6001400d8583019612ee041807f0f5212a40c8c94b1289006e00d8191010601fc4e040cb819624ec4a2889d08d316a44588896819711ac23185630422193406582a500920a343e5886501f603641f1c41f068f0fc4140c38d0419032e34f846d08de102c021889d0ed6210c2d488970a3e0e942f280ca8087096c4a286c70c62239c3a3801584b6158c140801480370644021801a832324ec4a289dd0f95010e23580490f96010c432404984b6153c31380fc80870b2c015c2671481006e34f801b006e1dac3e58267005500de12d85c280571a7c168846d08de17943088163095200ac12d889d10860e942d488968057012402185630f220f1a00dc2d108d611b4237801b10ce1c4c3a985a90bca0644431401b8056006c00b872b079e096c47e88e680570b44236846f006e099c39b802b0bca06461cf80cb8c22293a01bc0370ed61dbc2d484e90ecd00de16882cb08da11bc2f2861102c612a41cf8a4100571f342d487c8800b09fc0028085005620143e887f9006e1fcc0c887f7084e03a406586e90dce1bb431f86a107c50646015800504fe021440280370fe61dfc38087f90fa2102c1a384690dd21b9c376863f1246192c35083e3086a10dc47587ed042a0b3c2dd85d90c0e188425d8253047a1ee40a0818f0322171e0da82908b770aa42b581c30515149616982d1115d0f8e491856d05420f8c25d89190fea12940ae852511d61fb410a8253119d149616582cf060e09a43f644bb81fe1ed2234c02b000a09fc0428805006e1fcc1a387f913ca11ac48c87f487c7118c23587f507ea235c2aa80c3049609a43f6835b842a1e321a3c02b01d104a62c282d105a615b42b484a3015e0aa41ad88ba81d303a440040cb8fee1fe423389e4806f1f4401b80cb04a61fb40748128819703a440087f908621dfc38087b502521fb41a386e90dce1bb44e8896512461a842b6856905520aac51a87f508d60ebc4d383e5094a0d740658a48868f1fe407481290fda0b3c3da880112a628d43fa412991d62002074ca310fa100de3fc84310efe1cfc38087d101d2200409480370dba1b5c49189d10c7e23d44a985830b0a0e143fa846308de0d1c3da88eb0fda085411e87b9142603140c788af0bd216dc2df87f106320f221a3c8a307fa1fb410a8286806f1fe43e880e9100204a4218877f0e7e1c042b6856905520aac1f180370b0a1ba437689d10c7e1a8425284a306b6176447587ed042a08f43dc80e5031e297c1e5404d8f02003c35540378ff21f44074880107c610c42b682ab055215a4094877f0e7e1c04237846d11d61fb410a80370b061ba44e8863f047a1ee4062818f0322013201bc7f908da11bc3bf873f0e020d1c01b43e38f6a10c42b682ab055215a4094877f0e0228d43fa846b075e254c37486ed13a2259435089a707ca12941ae85c50c2a04ec0b14129859e2762074c7f908621dfc39f87010a9e1b1c36286cf124623d4350856d0ad202bc15482ab01d2160c2c2846f02520d1e29187fc825322bc03485db0d6213fc26b852481d31dfc39f870105a60b4401bc8af0bb6140c3fd402b800a00dc01587eb01d2216409480e910b21da44dd86dd1276259443b854f113e0d1c07f87cf11d6207448c89bd10d109b642389b1113503a63b489bb0dba21dc108827f010a2672015c03704fe001404285670056092c13687df0ef61cec3ee842708ce0c444dd82cb05a60b3c16886dd0dae1b7c3e989d112ca23d435084690fb20f8c3f3866d0f6615541fa84a50fb603a451443e38fbe1f74233873b0ef6092c12e83e288d3119c12583b10b720f8a136c02b006e09fc0028085049a096c12c84bb04da21ac408887f0f8619b4234884d0b0a))) (q (ReplayFast.packedGroup 6 0x9643e5824b084223a4432887f086e10d42b184750b0a0b44169858107861ea43b5872b054e084432783550c6625942f985db02fa08ac4ca81a2808f21fc3f382a70ac60844023807d10aa072421889bb0dae192447a828d0516160c04c8584808f1ea43b5872b10fe1f9c15385630422018c439877508ce0c444dd82d305a21b7436b86df0c66194447a86a111b2089c1128179073a0472015c4db000a00542b385b50a6e0a9c2b1821100c2096c12e877b0e761ecc04187d9086226ec36e86d70dbe18cc32488f50d42011c23387dd0056160c146828b013307943d0408380c2001400a85670b6a0f0c12d86fd0ef6094412e824b054e158c10880830dd21b9c31989230c9626ec50a856b086a02642dd828d051617742fa861b097902661e1856305960b4c16883788107096c3be825d0e761dec1288255049614dc153808313761b7436b86df0c66192435080478ac6161416882d3042202bc25184a5023a14942f2822b0c3218443388163008a011c08a83a7051e13843cc40838ac6161416882d3059616041e187b30e761dec21a843714821f6c1bc86dd0dbe259435080cc80c323dc00a8061010603443ee40838e761bf43bd856308160dec2c2838508de153c2b1821b054e1b1c49189bb0ad610d422e4061802a02042b1806100fa0c44253884a810310c4166407d8ac6051c1ac832a80c300542b1806108ce018c18b854f0e2e1e5c1a040638786158c195821b0786158c19581fc80c30f0c2b185850656034418b4029875e0f841988842804b1294251813b02c60e8c5234015802a1ba449d80250fd2251444e4025800a005401284690fcd00962fd86e91276251200ac0151102009443f40158ac6001400a85810052179a024c153083900de093809f0181005600a846308ce00a444e88730e5a1eac224841908360d34482857b0a1e0ca409383da805300a452287e8805300142fd800509d213b42d488408037084403e4015800a005444087df003621fa012c0250009009e1088227051a0a2c0558145020500963ef801b8b5213a443e40158ac60844002801b002a161416982d1004a1dec39d87dd0fce1f641d884230052097448640258ac6161416882d30b02009c12c802510ae1c3c3c7874f10aa212c4c985a9006e1b1c36788530c621a8428e80ef0a4a176c1cf8425094500962b18585050604944398433085e0092013c5f90ac616140138423086610bc38b87570f2e21cc12d894512761e42013c5630b0a0b441698211004e21cc3b587a900530ec451c4027928a032c36786a106790056233846f08da1c5c3ab87970fba21d4425887300c200dc4a28049002a1b3c16885250d42177c3a886150b52058c438839f0951006e002801b004e00a43f485a90fca158c2c0851b0fc500a601485f90ac61604219842f0bce009605882590ac6161416882d30422264c36386cf0c621a844738229067a009403186ea805300a42fc407d854a2832014c5630b0210cc2f385630b0a0b44169858104b600dc4a286c70d9e18c435088e7067a02043b785a90ece146c3b140278842158c108846308de11b4013877b0dfa1cec3f387d90832106c07d80290f6609744c980b10d8e18c4325822705461d4429280430b0500a623587db0e761bf43bd846d08de118c2b1802b0b06010c326893b0a9e00a412a404385220a340e081e50ea222ba015c2cf03221f4a013c0270bf2096425080b1005601f43d480f3127a2512015c25908da11bc23184210816158c1088061113a1cac3b5841b01f600ac2c185a9112e147c45787510546172c112402b80c21dac395842f0866096424f846d0ac615fc29287510b520a8c11288970c6a18bc31b81fb0d66192430285ff0a75009e235846d08de118c21085630422009c3c7874f10aa1ef4424825b006e251436386c50832106c325851101f600a440582cf066e1ee45098291031e16f2014c0d9068d009e2058029004e1ea43d685a909d21e9a013c46b08da11bc2b18027113a1cac3b58819059e093419b837705461d442d488af0a3e225a013c46d0422096c01b89450d8e1b14318851111ce1d4401382cf0e861492014c46b08c610840158975005100ae3e5886501b20d1c20c402988d611b4205825b006e2514363863111ce1d4402182cb0a4a1cdc01587528037102c2b1800504fe006c014874d0eb21f4c40587830366032a014c21108de11b423580290ef61bf439d87e70fb21f4c12a854f059e0cdc1bf86c70d8a23e43188511019e1ee450980b10b7222bc114816f0b6d00a6236846f0816158c108802904b2020c3c7874f10aa202c4c98037059e0cdc36386c50c62192c28880ef047a1ee450980c5031e22bc3048623020a171a041c259081602c40418061113a206416780ed066d0186236846f004a0b44030402988d611b42378563042200a43c7874f10aa202c12d82cf066e153c36386c50a22033c11e80990d0100a625d846b08da11bc2058563042200a444e872b0ed62064167824d066e0ddc15282a30b52225c28f85e5073e18440b184a90d3e274431f85d5019d00a61088049128a1b1428880a9004f0054013802904821d0a00ac25b128a1b1c31888e7002902a612d89450d8e18c447386cf0d4224ec236846f0ac60b3c168881b0e8616a42f28791102e18441d18a4e8037102c2b18211000a) (q (ReplayFast.packedGroup 6 0xc7c0a083cf0cee192414881e106cd01162d28563059e085431786370a221924480823d04760314386865d008a0a842bc8421079e0c8439040458766158c3788013051a0a2c0b981e10b82002c3068629028201140da4069801a0b0c35585a50e120b3c10a807b00d2273c1fc840500ea1c54351865b018e02c4221823d0542089203ac709059e085400683f9080a1c543518471059901a600686bf07fe0472013c709009e1c1c03a80270e0601a4217872c80d31c1c02780270e061cd42298563059e085437a86f10a9e1b1c36289230c9623d428885ef0e9a0e1411e823b1426052403486290ac6085416785bb003e00340108233046a09bc150868d0516063c0da4027893a1cd4006807b01021ae41538563059e085437a86f100261b642a786c70d8a248c318864b11ea26ec2dd85ef0e9a0e14187801b06be009c21e408180f60a9c39a82cf042a003448f83f907fe101438a87110d46031c058825480f7007c00e824b049e094437d80f90e5901d602787350e12158c38382cf042a1bd4378800d0e3a01d43558311054e03341cf89bb0dc61b7436b86330c7e23d43248a1112a60e14146828b0d820794457860900f61cb413c8081049e258437d4081844e08f408b814080f7114c0404075809e1cd438487070ac60b3c10a86f50de2007c009800d004210bc11982350d72092c150854f0d8e1b14491864b11ea14442b681030b760a2c5088385047610d42ec81e10bc9013e383804f003e00340108075084a117435d834505be0b9c17481bb00f611a4381823305e608d2234c00d091a196c2488715076e120c372838f0e12157c10a82a709ee13e42f589d6868b003403a84690d720d1403a858a88d3166c2c5445d8e0e11a4229872d0b2a117424cc9250dfd11a63838595084a01d44da800d05861aac107859508c6162c16f82e705d21c2403d8491091a1c5432d8565076e152c4d5864304761314392442580ea10920fec3b103f910962128588810312742e48080884b0034234419d833a1ae2040c71d001a02044dd86bf0842277a1f9c5c50ca60ac21a2c59f033b0fcc008414d841a0fc203ac00d0e0e0d14212814d0d7201d400e802107e61ca434c819d09ae11d637f820b035111ce247858c865b0ba42d084850b1904562af8114829b0ba4006859b0b1a118c2498157029a1c5423786a313521a2432180c7003a0034010842f0d56083c127823f031a11cc19686fe88e7064c392446f803e007413d80f483fb02c40fe442f803e00842174425868a1094174800d0b1a11a62cf80110d3213243904425801a123c2498424868b14cc1a242c3803e0084161445384960944229445d84960934229c4990e0510be1388232884b196c1db871487e7139c38643dd8ac60b4c50743cd84ba05e20b1c47302c50f1e23289b0874706641708248873f0034210843113be1afa1cec4e30d190dfe00e802106fd0e0e0ac815305350dfe10581ae86f70fe41bcc5b112850dde2d285530a2a09e437f43718dea1bc4009822901fa1c6213ec27d0aa9011e1fe804686c716c448940f9880a03e21acc3af016226944d44355875e174a1a9c5150d190d16298807a86831374008432f85be268a196c27903550cae173858a86370ebc465431782ba129218ac38f08390b46299858a859b1bdc00680c7047a190430789a905120edc35f806d0cb50b161f983d685570ec449542a5847e271c1e64283875e02c433e83cc84ab08f4112c8c70c79073e14c81cf053d086e3ce800f0eb9084e15685050ad507f6153842b044e23f41e541fb829e037a0e4c3b9065a0f9a053c0a70426089a0e0c5af11d503e60b580f883671e1c2718a5683470fbc1c9820c83230ffc471417d88e2217a0bcc0b11326189c11341638a3a0cbc4e541478b6203fa09dc5b111c5018e2f08062824b1b5c328841081d30b1c22c80e8823b007c011871108a60f72074c2c7142e0b1422b404b809619ca072c00501d216bc0724115819e040c2ec843509fe15a2081c437055615b2072c0cd0ffe1f4427587f0819f0aa404bc5010ad5023e4b289d1051203944d04043842a08f406783b5011e025c02186b681e7064c3dc40ed86c60ca201bc41b006e0f6a074c0e9019b001400a80cd0fd503461c189ba819b14e444f85af113613ac42340cb89f6213a055c259131d02a640b87c91146218a04cc8ab044d020e4dd89b7094501f621389ba80c71ab42834015802a00142d784de80c309a448b40498806011e13d85568057012420c40158ac6005401587e7008e092c12c824d1032018442a835310fe10c44dd86df0d421b5c47a86490dba18cc4e882a70ac6084403185850b060a34145838508de07941a240638f961ea43b5872b10fe158c10882d305a20f1c08e80af04560f2c322852480c300ac3f38015008e093412c887f054e11d4030877513761b7436b86df0c66192447a806280c300ac3f38015008e093443f825908ea0f0c12582a70ac6084403086e90dce18cc4b289230c9626ec50a843500fa16ec18a828c80fb00ac00a87e7008e0184373892310fe0f0c377406180561f9c00a8047049a21fc12c8475054e01844dd86dd0dae1b7c319864900c71a842b1858505a20b4c3d4876b0422047405784a5045614942f2817902fa188c3088163022a175a030c02b002a1f9c023824d1032) (ReplayFast.packedGroup 6 0x6aa0cec7a5033906463d2819080731e9401c40578f4a015a0c7c7a5031d06363d2818c87e7071c1f944558f4a112c223805683af075c0c543918f4a123424789e0829f0e4420f88f3083204ae095814e81bf027406f44518f4a114422a8056894f129c450855d10ed129e2ad856110e9128e44c855b113509be1378186865714cc19544a18f4a003c34541f389ee07cc0dd4133826608c224fc7a50b4a01aa22cc2790aad0e1e13c85af0ab1053e0a78458864714b42c440e985d20b9c026404b886211ac46483af0ab61ba437386ed13a2259449186a1134e26841f089d30ada03a41918121066a14140254361870e0d8224cc2cf042a2722120c2cf042a0902249c0e50fdd12460ac824482d31e9425781690356150a047c08f094911d63f782150fd911be1d788c50ad111b64168829099220aa234c7310fa51176028846088b302840884457899a132442044538ffe1ff426987f0881b1e94007802e86671034426842b10d5065e1d789ab0a960cd41998643032d110e0ab81f68877124449944358f4a003c35d41f783ee087206ec0dd07d908763d2821c885f067c26f4015843e00521acc20f06b1009619e802485470abc15144258abe16ea188c55f062100562be801483fb08440fe4359849e0d6203fc07f13850fee3918a588207157c08140cf8abe033a1bfc55f06fd0fde2b1874c87d3158c4f943a384ca0e8a0fdc0a103f50efe3d2800f0d310ed63d2894c87670ae42bc43a788ce109c251439f87d2237c4a9439d8162093c113438588da256a1bfc2a70ad50dde137822e86e3166c07f435385be162a1a2c20f14450d0e4dc8582868310c44e9433f876e11c44c8431f887615b218ec439063e0f2218ac5810a321512189c0c30c3d05e612e817901621522187c10f0539012e02583a685ff1a0416bc63d119d0b361db8a3701e90b1e105853e858709ac2a94075848e01d412242ad87ea0f52152c373026a015a0f0c3bd077d069e152845903c2069c15d8576854b15e42ba82bd034d0a8e15382ad05ae195c2ec429b8926095e174858c84ab1e1400786bc84770c5420d42338ef2003c3514229841e26aa079c86101e6208a002c005062501ae002806a844b00144c3421d800a08720fac005058d01c6002807080df0014037402f800a00ba039c00500e500c6002803083db00143aa4033800a00ca0f2c00513e1078600284568357001428541a7800a24fa0cec0050a25064600288c080af001402b418f800a143a0c6c005117d05be09a812b0535052619483da827f15842388580827b04bc0434045800a0112074c46b094501162d580e8801b16c40c840058e420114002800d04d209941ce86b8823b0cc408bc3b708ca0f8207ec1ed061503de1db80f6808b1c34390800d008903de23883e481eb15842388584819b0edc23283e4818b132400840978a6212342c84081827a04fc2c2407b81b20fec4a0407583ea066a036c0c7051101a6215855d0ad9013e21889ba804f186c0c1402383720bbc14f4021863a16fa00fc1b9053d007623289a8802702c41d78283044e18bc31b89630c0a0cfa002c00d000a1aec01383770e5900160068005004e1cb4383804f0e6a004c35f89df001a008419d86ab003e279c20186a3049e1c741fa871508d6031c386820f08420d4c00e800d004209e41bf81ab0022063403489b0803f008c00f83ff07b1004e009872080d308fc288869a80270034013872d00261bec13d870d008b139437f837f0681004e383800d00420014013872d06761aac027873500261a3427286ae802702c4127855b041e1bd4378801d00260034010827903560dfc0c6801109f6011415782ad00d208a40bd806d0ad21b744e885e3079501b637a86f1002610c421c871d0bb216c452f855907f21c5438680c706420a92034c00d0c5e18cc28886dd047e15a406180c7086210ac360871d0cb60fe44a04045813215aa021c2ad012d009e00686af09c21c82002c707009e1c240138005008a1bec39a800d0d721aec16186ab04a201a4021871d0c7605ac00682c30d5609441678215003e007411e80c301ea09dc1a940438ac60b3c37a86f10026153c36386c50c9623d4288895307ba160c1c2804280d3003416186ab04a21cd42b182cf042a007c00e86bf00d21c7400a82770c7608f406180f707ee153c412871480d3003435f84010239011639a800d0d72095c16782150c7608ec03480450e4101a6006819c808b0074010818d09c611d2002c00d004e1aec384804f0e6a1c1c2d282c30d5601a438e800500da093c02286c100ea1afc1fa89e680eb158c10a8423076201ea036c00d004e1aec2d28074800b1c1c00680270d760b0c35585a5000a093424c4005801a009c35d85a50e0e013c39a80690dee196c036871105861aac3848005016201d64b786fa808b1c24167821508d60b32002c5a5001a0b0c35582150e6a011437d8343075e001431e88f90c620f2c0f38226800b1cd413d85a50586158c1678215003a008411e823b01860634237807505fe069c0024075875e16942bc842109822682022c5a5001a0b0c3558563059e08540228227054215e4210807500f713042dc4075842a089c151822901fa1c3403a863d11f20f3c18f8371093101d61da83b3042a1bd43788013047a08ec0b78a5f0b82002c2ec860d0c52))))) (q (q (q (ReplayFast.packedGroup 6 0x179c26d843108d3133c3ef424d88da11d42d586db0dba18cc31f824d08d21ee40c987d10f660a9c4c745e5909e1fcc42986d50fb113fe48780a882a305440a6446f92da02a628881270a2202a4130c8790c9a21ea093c27104f2049a054c0a90a220984442433788de2182130c88f09ba20fa054c511015204ca095c8a110ce13fc32d40a98a2204ac13089610c9214442f989f7086202a42d5851b0db613244b883368b5711d43ff88170f9216ac153824f01620262054c51107be08dc05484c909a620f2130c5f3010a179442c889b111a21a440284fb042211ba095c51102561acc099c88b09922262095c12b04c21a8a095c51108ba145c095836508c20afc09946b38a221ab62f286488a23237446982790d5a14420cbc24f032d0e861d088ba8d272074404880d0d26204a358c37306d6151a356c0e50d5725f441446a789b21f82352c84709ca1faa288c0e51055093644287fd0fc61b5434a824d10290c4e44988511056157c33886dd0dae259447a887b112a2184288817505960c4a2fdc24d04b21eda1e7c339073102a64298887108217ec05487ff0b560c8405886dd13a20f3a351c41b08320a0428e426188320a041f88261005d16e644c851b11410e56443851b111904ae09583f1041a0e542dc451786e6145a19bc33711191a6e21f83ff07a91a662cd858d0b1214c43374697801e1a42324c64911191a562cd89788c93132444d45f38be620b22f2c5e5107a221c427887909b6138c1aa885e8bcb15f432286490992179442084eb11911a2e30785ec8bdf0cc44b442638d160fb203ac2630bde171c03a469388d623222b5c56b10411a2e1f5828102571064095841e8cfb0b9c2c8467b85ce0ba4222446f886211ba035c59500d5053e1ca814e8ce7174c3fa4671911e221441585e709f6157c2b4466f85ce0ba421a466d85e219a630a806e8c3f157c30f466785d20b9c19184448c2714bc2c546018b3e0c8a28fc25b0da50f8e1f1883c882b105430943e3910a213c300885e82ab20ac411881f0a0226420a8c15502a20f8a088c51f083604441ed466585e2198600786be8b3b16742c44025804a0a222bcc30f0d69113e0c7844f031a15e232dc3af0ca50c3e0db830e889b113415d85768caf06442b882070609194e2b186a50c9f158c517464d899221f2324c4c910a5191626488628c77025405b428582b20a120b4c2050a5605a2184c2b705b60c2231bc82704221fe2311c3310ed9188616c8505856e1882154c6230a0a0aa450044c1881a130231ac10f0c2a24b414f848b0372003a316c455098118ae007868c8c4f256c4c585848c47040c4c5462185320a5c08481b700ad0c7e0c884c0855f0abc18f41cd839a061a30fc2a704220a2a30cc45508350c8e24683228c2b043c46881cf0532107c22a840d026a0d942304445801e1ae2206c44108890536206814c8c27073c22a445d80aa11721d2c84d074a20d2308c81f104e20841aa882a844b16941124377830a0dda304c2b304e20a5c0f58304897320f4427885f09722212301c7f303021f62300c3af132117fe3ff886310a617ec40b831b0f9117f62cb89e8882f105c47d45fb8bca214a03cc0790e9117e60a983d68beb01c4039806f018917ce26488288bdf098c36545e78b8621422e4c5c910cd179644c843110f9170e2e188928bc702142b64249843a10341244377857e0dda050c0a1005d177e418882708622082273c4e7113d077e0ef88588b7b16f42c042c983a60b222ebc28b028604122eac86113521f1a116c28f045a0a322bfc55f0afd174e41185c91375173640489911029172e19e879a8b93217421888488b8f027401745c3886221ea2e0c25104ba1eda19bc829066e204a2dec5bb0a36205c1fb882c8b7720ac1fb8814818b003c06283be8b7313dc03c81ba8b6f205c3ff8251044d16d600783bf09961a422d5c82d13761ffa2d4c4fb06fd169e40984c9102d15fe153828e8af70fbc04e81ec81b7036c01741538832054c20e4475900e11d22b5c2cf1015054e0a981108a9f20c4167881a8a9303b4194836f083114ee13882308a73166c4a14445888a015a276c4ed113514b60a8841a8a3f03b420c451d87e20fac1fe81fa81e7203407987da83bb20bc4008211051906260c481dc8a2b003c00844b9866205ba088c09f02210bde2aa82f70971144e0428563106114462c2858309d6146c27e412781ca11b2088c1270221143e108895e8a17214c1d788628a03208c1d7882089b7136c42744ff9142219c235888089c7138c42f44fd90f611ac43044ed911a132444a44eb9136218c235887c89d3223c198884089cf2194235887e89c711ac43c44db886221e2062c0c50d21014e02980550591135e1b4836f097103061ec873d0181131616c829884c3036c1f841d585c60ed413082e1081a091a0e8c00f0d8105be1d789aa825f0dcc2d2816f061204bc02b81d1052d05be1b981d500ae05bc0f5850901110b060dd84f6857f0b0415f80568983106c20c8109069a015a25ec3f507d50af61ff891e800b169400242b7856e0ad402b42bb857a0aec02b41a78b4e069a25dc2d9048512be19889aa8953102c37988ee854b1e9415241a78f4a069a022c7a5008900163d2800480d71e9403542258f4a08920fac7a503e9003e3d2800e83cb1e940f241ab8f4a) (ReplayFast.packedGroup 6 0xebc2618228809b004c23e847902de127c13885b108f6118c0ae80c5009a21444308895110a224c40a888f075e13ec2dd86e90dce259449189a914021f1c150816b061a07bc183404d809a023c2d389f7075e0552026c49f01d621a40ef804c82bb004c23e847904e216c40ae8169077d0576009847d08f205bc0ae89f882df09c42d8813b03aa03f612184ad01fa09220aec01308f209c42d8847d02ba07440b4c2050a5605a4186836d057d0576009849f08f603ac23183af009a0ebc0aa8813099a2022026c847009a2072094c01308f6201423185630fe61fd41d785b109fe1ed40ae89d881d7157c2b188a0804b0094094889f105e139c42a8891111203ac44e819d115103ae43283af0ac603ac43f876b0f521cac264804b0b0216140b7868309860f820b7c8f9124628b415441558ac608545254129804a03a645480298b3e00a419183910cf6184a014c59f0cce1632012c0290026118c012885110c220ac3fe83af093e224c2af8155112a03a40e0831281d320ac40a83250b750096012849f122a2374099849f0d59023e322885e809b085425740258026118c3f787f50ff204a43ff804d100a158c28d85810dd21b9c37689230d42127c4b289d10fe6200c0128431011d0136009848d091e166c07482d1009904a60b7812901c905be246848f0ae601320b2c9b71361057610a868b135100a621980b310aa20bc0ae8865112211ec44f8463075e193c341802882bb0cf4059c433016611ec0ae8165093e224a0b2c5b110a221841d7882b112a158c108865d0c5e0a9c27f87c70162255c113415d886602cc23d847908fa118c0ae8833093e20842508823043e0a9440f833102de11d413482e10486066426c87d482bb127c1088433016611ec231821f02ba0594172886682cb087c23e847908f6118c0ae81650abe16c423184ff09be09e42ac84ad007206840e8820106160ed40d641a184220ebc4d5833109d212c442341658abe0a9c10f815d042213fc0b281a1042221a43df81c1101a0fdc48e839c83430ebc2f6860f07c5059610f8165106e00e4095846e82cb157c10883af099a197434086d70dce26ec15782130872211c3c5870b0e96189a0aec857109216c40ae88eb09fe15aa0aec4ff0072160c095c27903ae0e1a094c5af04f2082c512849b02b22812045c545011614fa059c43308c604ac3b1887b10a21c8c430882b075e08440aa88950ac6193c2f585ed0d3a1b9c36e89010166127c2e1812911250556246848f077e166c195412b8866118c10f815502ba04ac411886910c6158c28d85810dce248c339849f10cd04ae0aa84630256127c41685df0c2104ae0b2815d02aa118c24f83af0256068443e84b1110504ae2dc812a82cb05544fb415d8b36123c246815d065612820aec48d091e05940ae819784f6243a0aec48f091a118c24f82110b36065c42e88670b9207443df82a705ce02c44dd80d10b161b740ae81f10c6610a418541978b36065c21a866f05a1065e1d78211054e157c340854b0d06174414480c303421f0c10d89a9015620441d187de82cb166c195866082ab06742318165106214040cb808502aa1a0c0e088070d01065e246848f0ae612820b2c21f033a16bc2318211032e0594119831504221304172423382ca0674231848d091e15cc0e88435075e157c4d583310635059613d85af046603941058a25093605640b24233891a123c2b98660832f087c0ce846304660a0c0e08196862b21a442e88670b92158c2e9808301ca1b5c1cd820b11ea0c52172c8a10ac605bc1988844832f065c4348867101a174c4b883f6832f065c3e1888110220a9c1ac41978422068439787ad0ede22843e6854f1036158c0cb41a1875e0682141c5af10920a0c12ac2c301c908ce231848d091e15cc0e882330cc2179412a826905ca09222f2c359054e067421a457385ce165c309431b801e1aba0f3c35903ce0c6a2a1c1d30a8513062af8211075e068445e89aa8867004c444801311221334421433d90aa0cf441740b3816610cc1e5416582ca0c2a19ec33d0a6e22a2258c51b0ca50cf643f8865075e068444e819d112d0b362b082cc825f04bc1d64129867a04a20ebc5b303ad014602884c081d70cd407541db83b6195a097c573025d05a625881688aff0b6c304452d82b214b2289c2110afd143e2af850e854b15f428941db83b60a920d0c2110862157c0d0413982720412048c0910459004e24f80128bab175440a45ab8d4a22321c5c547071605b20a8c5890b1a0c8c29781508b07214441a84d90fb1033e1dd899a804b033c218846b1252040c012456b810a214442c87f31016214c2b587bd0a360d144d785828507216442687f3101615ac3de8909135e0d1213ec40504f9004e009888b112602a62668844802702a449080130506115e442883d09a6221a141c01308da02a42d888eb08ae2144054883f064213fc141881489ff16c420289728507218442885b10f8e0a0c48987fc85070854153824f0505115e0098456849b16642a840138152093412584ff04d209c413c827b124211d44bf88291026217c3fd87c5107a031c153801289ff2144427827912f911be27287da83af082c0d781d703160c340ec8a06849b02a42d68552815302a434c80a90b361634165869508de13fc125827104f209ec23685e5049a)) (q (ReplayFast.packedGroup 6 0x20fc270888481fb0e94429408f91321ffc153882c8053023c07e8029025d057617385330b1d04be04780fd114d04460b7844481fb03f408888a50a4e1672088c8a50a4e03f42c882e9114a1804452812f01fa149c088844b088e06ac0b6859f0a7904be07e812e82a3033c340413b8a6619f207ec47b01171234047813b072203f4045889681fb023c09d80fd108504ee23d848f091a229404585b4826703b419484f706d207ac2a0412f85be04b62cf858c8257132c26a883c811714bc2cf82050115040618382c9061503f626e888881ab100c13a8556816703b408084f6811f166c06a808f0166166c195800e811f023c2fa40d5891a24ca047c0b30b360c8c2b98a210c560c6c2b9808e8167166c24782568153156c4dc8580810f04bc017c5a51249004e011802f08f60cbc00940518a320352017c023005e11dc1fc85b1146a04ec054404d841e28da017c0230a9a00bc2d680510166004c043847908fa09c402681690941014601788dd005e008c2d6805105ba0b6c09481090a520eac23c854504120be420684b680a300bc028852b01f9049e4bf8127107903f60178051004608142d6836d0a8a0c2425a855080a300bc01181a700a204a4095866901f9014601780230252069c2d6812b0cd204241d580510a7904ae23c847d021104a62d6812b04fa00e2093c6a7110903f6294810880a301440d540d58ab60d0a062c1d9031500be011854d005e02cc043804d08d9021e09487ee805f008c043847908fa16c401784ab0882103406281ff061100be011808708f211f406a85b108c60ecc0628a1d005e15fc0f884ed0ab602641d784ff009626a43418453041e1a0206ac5b102760b6413480fc817700e40d740878046021c22082b7081a0c3c2fa408791a217d2042c20f0739012e3e387c909921f12017c5a71029008e025802f0912008c2cb815080670b7c2c64023809600bc244801303aa0574025802f0912004c0ea816f00460532017c02f0a22127c019804b005e004c2458487143a0314093812d010e137c100826108c617d40f88085086203542f18569054213e4118822f017606143b0805706060d340fc81f2810f012c0178013090e0ff4043412d893e00cc017801308c6114c1308a1d03e2021421880d5025a26ec2f940d58dae1b7c47a86a10b7a09b2043c20d01a900ce025802f0026122c2438269006616bc5108a3502120814170808682130c6c315808f89ca1a5a019c0c505c21ce42fa40318e3e1d7c3cf88ba805f127c0478031009600bc019848b090e18d416d800e80671a3435784e50d2100be0258109009600bc1a68033026500be025802f0d45023e025808f1442061c0258a210916121c04780c505b618d42fa4187809617d4084c635021e0b7416d892d029900be2308109083e00bc1a3408f84f2169411282b9076628d40c881db040e023a018c2d904d2012c39c8030825f169409783b282eb080c0cc81ac827b1fa4272884481ab07b406a83ee8267147420f40a987d60fb414080a8825b19c444940a983f6107a018c02f0062091a043c30b060a04b4043404b809602a4075c86110be2884069c4cf0fb502a6025809990be1914430408f861a0b7409e4081813215b2025c54d004a0204025833b0566023c16f81df039a0a5a047c04b04e2153401282b304620294040819d0b5e023c428887b112a224c2f384fd134207bc47c82cb0d3a0c5c183408f943e023c43c8081144225fa047c04b0a9a00940408271056608c4052833b033a02a42188a21134207340c38677052e15e447a82cb12ed012e040819d0b5e1534012804b05be03ac2b983230b1a075c1df843508c61a5c047821a809702040ce853701a6012c3b187a310a221ec3fe88951126179c40a83af0ab6083c340863d0d061a743738175015e267c508895304722632025ca1f0102012c43c8a2108d1012e04080d3033a02a45108133009611ac26787ea809710c4464853708621a4c3f888470f161c2c2ad804a82671fec409888d041e156c23584b8815302a444540d38a9a009416c8269048a090c2d782c311c6066c03880d3080d02060408271121e0204138854d004a0acc11880a5093e04cc50e8261110a223c44a88930bce13ec4d08959068104ce040849f143a0984138854d004a0acc11880a5043e09fc0998431134219dc47c89d111ea1a7436e81a10992128c2b4850309d61b74218856d0ad2172c470811f07e506864468395133d04ce24f813281031534012849f0102166c16f858d02ba008c0e881d70342025c231821b0cc2023e21888c90635020624f8261143a07c42a68025010213b42ad808f0ffa22144478815041e13ec19b408f8ab6169c10b88870ffe1e9c393804b8096023c4cf42178ab6146c264899f0ff6083c2e7408184c209fc11b82d904d2255428280c306a213b4218855b08d605d4341896511f2248c34f86e9023e24c41a0856d0b9612944cf895307e602040f482a283e304cc44941ef8ab610c4235858511862682010c9d10bd60f2410c82170041077e2cb8272812f008c04b816f077d075e24782f10b1903ae2fe8597064603ac239866083ab164c227844d0ae907460ae802302de10d20d0c15d02de1a5c011c071021e008a0b7c48f0cd905762468097069e14c445a841f08ba145c14a84f681d70bbc332408f88d6) (q (ReplayFast.packedGroup 6 0xa9c011885100d221ba011c9230abe0844264868101ae00ec43884cf04060e1c01189ba8077248c1d88853137616bc1d880d70c9618c42af82a70ace084410f827f025e103c011828d070e0b2c30182250076276c12c87bc82a3060c27d876702a2218a0a9c1530f1e00c43d48631048e07fc12488d8849b0e1c13c820b080602ea124ca210ef606043cf42478f4e248c1bf84fb0f3d07fe2d781ff0f5e092400a82c3070e1e0c2018246849316bc006878301fe091e127877683ff0dc4510877704b21dea0f4c32b03d100c6020803d00b6017401f8059006213843c54153924626ec31884310f3607fc3d481530162091a0a9c2a70422089c0a9824789fe1dda0a9c25902a61dea0ffc42b0f2e10c43cd8631054e08441e6877703a60ebc1e28793044e01ec128878283a708442af868083a30f1434041cb804a13b401281a6837b043c14e41a7944216aa0bfc02b01d210620aec4a702ba15b445041318262028a0bec26507460914123823304920fc20b2c17d099207fa0b0c261034e058423384c910dd0586438846710f9014e05c83d6807709ec0b5830b060e014c0e98057026200ea0afc013094d054e2d8892481a32174408886b0ff2020c3e1409787ea278c12683d8810f0b64043408f88460742041c3b7049e083c17f4079884e274c2338164806f00dc03ac1cb088e188201bc025006e108421f844908aa111c43e81bd111e0184275807906ee01d203cc899105a226c11087a70e4e1d9c3ff808f01060344054837d02be05844208523074100de01b84ef02a605fa01bc09700f2011c15683db02a601bc2e3834f09be00dc074826b092101e601280ed0652152403080550a6a01e416040978d360ffc04b41cb8396043c00f841d047600b4296841684eb0a9c042402387f20fd4011833281bb100443180d901ba29541d1847f0059024605b8007012109b6087841c84cf16c448c4263885a1772103c3211206081a12bc5fb0f6a094c3f640dd89020372126c36f065107a60f4858884930e4c1c68418848f122c243802c847326bc484423385c20b8c016422f82d616cc0c2422987fe0de20eec82b0d5609e42a985af08d9052e0b58267061505160a2814b03b903e61ef80f8826711ac1cf40bf8a5604ca037c0bf00dd041e083806e8217042c03740b9817201ba087c10f00dd027e04f806e811b023403742258fba10ac3ec4221808e1f2208bc59b065616242c6853105d2003a07cc5d50b9a0f944c880c70f75024e08484070a71011e44788410092214c0098871008e0ff4202886310fa108c23288c9110d011e4e78049002621c4420888f01261a0c023886306620cfc08b889b049a21f2049c8f90092004c4388853113210ac1d880e30f4e1c9c049403b807603e2049c0930795087626984dd1109062e1fa8458818b03140c580550715086e51080e484331f7c2728878842f0b3c188420d8a6214cc0164207842217b2102c7dd08e21faa101c7dd07621f620fdc50903f5028e051806e840300b4074852f11a907fe430847110dd05f60be886c83f7168c2ba8577026a15440fd805703a6151c259838a83f7168c2a982fb0d6107ce2cd835283df031c1298499135107a624181e883db0e5c07441e9890a00b20efc3ff11b5076e2d880e483b314a4295802c83af0dbc1ec401f85d6007a0eac841107a132441f416d911e20fc0b6888483a321044668886827f146c09f41cd8a6200b205ec0bd00dd072e468806e81fb2164426884b01fa0e9a092c427024a27f20d6c2e905ce00b20d3c88d10f2119c43641a385ba00b2039c89f10ca004443940718b4a244a037c06f00e601c4016419d911a1384423419990aa10ac43941918b3623aa044c1cb011103d607a88df01ed061e2c081e90b09061613b893682df0cb42cc832b126a00b20b6c9b10cf22332084c59b065610ec14d800e815f13ec4fe407f815e01fc252402d86360efc00784d50889004607b847112d5003e18d800f005a004426983be805b0874007802d122204220b4c3d906de278a090c4dd10e102d62d780fe8127248c47c855d076201a42b483c9038e04841ae85c50bee024c05a82210d01024e049868082bb1da4450414f90ba219c213885a829b1ba431f835a81af053406b8848829b035c4fa40df8ab6274c2b6835702320fca060c0c101bd04ee1fa813a818301dc0ab820d097902761ec80c1013a04ee0d188d6825f0ccc43a88810846215a096c15701d3125c012849a81af0ec41d7885a812f03b42fc401d876e0072014c36500ad0096014801301d2009423d80971266025c06b802508f618e4012847b02ba0cb428a40d7812e0094195832d025d025e2d0802481170414116408185da1632012c02900260092035c24f01010096045802501ae025c0a785890b3e27ec0358029069e22dc22e851703e5044644989bb0ff9035e012806b011604ec0a6816f01ae00a4204826281af035c10688f2804b00a404b80250222022c29885890b3e22a2088c13b02220ba42da4111811604b445440978276022c04b816902220d3c20f810f0d7105a60c2844505e2061c0b4409785be05b40458615012e164429384d10021061629881850b11061e03784f312b905b6045816c830b0d3c45a831f0ae206dc27b416d8b2a00ca0b4c2f10b2104ee045813a825f13441df412b8256) (ReplayFast.packedGroup 6 0x89c00d85c50bc217dc314868101220254055408d8786248c034837f0abe0a9c2b6842100e60054205835f0012071400c81530422023405587370f861f1450a817b0bba16fc34083b90f7e036c0be40ab92460dfc2af82a70ada0d7c00481c50032009c0a9864b0c62084412e80ad0b8a178421e80630c1a18a44c9817b045a1b1408288f507b901ce491802300d2157c153856d001205dc05a82110f961dd443f840b142a01cc3f3820b0d0202ac40c8265017502ae004801912460dfc2af82a70ada0d7c0e281530b8a1834011864b043e09fc1f4809b020a05040a280aa80e7087c0cf80e480d3002401180e900d206044444069804603a43e580730fce01a440c824f01dd01a62d9826500d103be07480230f9618c41538211044e02c405380ad00e61274004801902a6192c491855f10320fa4167861f02e206fc077856f01ea10f4207868081eb248c153855f0422054c011800900e603a431887cb015a029c11380b110aa192c40c83e9059e187c0b881bf01de15bc21080a506a20522077c7e704161dac2d9817709f20b1c01c81a903ee04dc0778503111103be00c85c50bba18342df8681077a0412074c0730c62248c2af82a70ada02fc074801b01cd03a62d9824b0b8201a40d240e78abe08440a980090032248c153856d06fe0d7c34081c50bc218a424e864b0c62089c1e2843d016e103c001822c817f0024491837f038a157c153856d06be006401381530c62147c12d801b00c502de004892306fe07142af82a70ada0d7c00c815300fa098a039c3ab0b66248c1bf84f90a5214f2034c20b04660c2c0b3802d007205d2021c25b034a0944408822f0b81005e2d9814a801318c410882a70456248c2af856d024610841bf835f014a005c4ed80b50046054c32581d3078a025402180b704ba093c07382590ed6227c444885510321f9c10985e1112218a4034828d0a2608b44c5800902e6148405f840b0eea0b1403940bf8a42176421e83c1070a0cd437486a9098d01a62e2860d084203ec207843d020a21cc24e8137083608ec074802d01b60e8a021c9230abe0a9c2b6837f06be02d40a9864b042217c42fb86070b8a084c0e18425111a0a3c169840f0209009e05a802302a6192c31889230abe0a9c108837f0ada010c1af80690786009c205842d01de276c1158017014a176c2e285e10bee18a4048825d01ce1dac44f8775017e210c43283b702c6149407a40ef804e192c49182a70abe010c2b6837f06be054c21680190bc218a4077840f145d009e03483c31246157c15380b50ada0dfc1af804302a618c410f813901ee0064013819f04b6039400d849d0879009e09c80f712460dfc27d855f054e15b4021864b004d04e6491802306fe13ec44440699246008c0a6853710aa157c1578069054e15b43188211085e04e40e8822a829b01a4491853706fe13ec2af8043054e15b432580f7085e009e09c811b0a2603bc0b880270c4904e600c892306fe13ec2af82a70ada0d7c02181530c9608442e285e10c1a18743148681030603bc04d81710bad03de491855f054e15b41bf835f0086054c32586310422276c115825d002e048c2e285e10bee18a40e8809080d3248c2af82a7004615b41bf835f0086054c32586310422102c034842d03321c3c3a785c50bc217742fb862900fa276c115825d012101f6491855f054e15b4325821100fa1a02078c3670c3d03be2af82a704220a3428981e306cd02fe21082c5033102d601a80b50b4207a419681cc816b00d42d0832a80fb103c0f081710a2500d601289230abe0a9c2b68745004a00d42cf8025006a248c1bf852709f2192c2c580ef087606b201ac923054e09fc1bf84fb017d008e01a892306fe03b40b7864b004613e42af82a70ada108407880b509f621e403e886c81df03bc2c440f182de165c4b685270b160b2c0ac861f036213dc059838f055a080201ac02301da00d449182a70ace22341bf815d09f6077c44d40ef8b160b2c0ac861f01d206c41c784f681db00d40e540bf90fa12a443840b590fa01f44384035806a16c401180b507fe155413c84de816b00d40ef80228077087c12b87d3049e1eca01ac03b017e16bc38d875b0046192c31882a7038202d448c881110761f0c42e83e9059e031c127861f068a236407780a702e219040bb86050c1e093407b81c90fbe16fc01a860b027203c205fc9230abe0a9c2b6837f06be285401d853702a6192c10880bf0e3e16bc0318425059e28ea05fc92306fe157c153856d06be285413f84a90076008c0a98213017e1c5c2f085c50b5e18a42fb80ed02ee060412687dc81db0f0c32586310abe0a9c10889db04560244127825903fd02fe491837f0abe0a9c2b6842109f200ec0118631042209fc0a6822b014a0f6c4f1832901da02fc2a4805502fe0e5c0dd80b2829b248c1bf855f054e15b4109835f142a09fc25481530c96084400c817b0bc21714314860d045a0234082806505a606d430f40ab849e05341fb403b8046054c32586311246157c153827f06fe15b41af84570b52084c43e82210e4e12a421b88710bc2171401b86290c1a205c1f482cf049e187c46c80a706ce01940824023802618c449182a70422008c425803b0b6213fc3e08275015607fe40782c30fb900ee2b3812f1375008e011884f12460a9c03440239246)))) (q (q (ReplayFast.packedGroup 6 0x2884005401984d225540408027000e0584130842701b609a44aa80070ac208dc13f8099076e006436b856d0542022a040c00d007d01b62788107053900fe043809b0006287a01ec007113d009e013886e80770acc11a826f046100ce0fc8159072e00b2018c2db0345009e044887309aa20e200fc809102a007c26c87d2803f007c40984dd1011007e51088168007007c1b18002803f000c2d8892509be000c0948126801709a416c82450486028400f819a8007000c48a800a800700c400181970015000e00580250112000c048803f007a009c3f687f500da1a0c1e189230ffa159c3fd80af0bfe288426787d0804f00fc01e8091001600940448003055619dc33f89630ba2166c040803b03fa07740f9803303da023c406808505420a141c18527004d023e0128089076201b42e64081924e002a01fc7bf0f8e00f41e180910016000c2188567080e1eec4ea83550bfd00f60c8800a80630424005c0310382002a00cc8f50ca216142c081870822104c0a18381003100c600180070ace0f0c0af84310026022423381d502da2544266888680432544442400b807a022400588091026133440a400b8006001c23383b10ace0f0c0af843100421ba437386ed13a2248c33a86a113a615b4208841306ae04640e3800b119a1c2c01886550bd6055410782b08043000c00384670762159c1e1815f086216141fb82cb03ba008433b89d10ca20202010c0070006119c1fb81dd0ace0f0c0af85810b0a0b2c1d88431007e008434780818dba104c2b680fb05420a6201fc46702da146c0474021800610c400384670ace0f0c0af8a11030e0ec429b8021107a221418e8385079200fc18c866b0d0e0d2420881250c2e141c36f81c70ad900865088467030e0ec4466870b107e0e14010403d8786004a005c83d0e3e26c40054021804200f2001c00304f6234c13040038006098201cc1f30b3609a404084bb12aa0e5c2214003807220ec0018218814f04242034045808a026e445813d144207c201ac23906b500763e4887d10c6205c3ff801d006a1a0a048c463022e001c271809103ba15f427e84c909d6237410d40918afa2604231801309fa132427585af012102562358465000e00940444091805618b40ec850d036e13dc0de83610a85023610481b70311022e05084c4811320e404487dd09ca21b203ec07d13c5022643688391442048203fc5a501fd01f6060813a80f70fdc32f835a80e720e4232883a80d320dc26c886080570434015861905ba073a015c15902ae1054015810d0532073c1a6813100ad019620187c3041e109c011c3b7059a1a042f582d50d061a74373801d0045018e3fa83b70fed017e26c87f0809f1a3c36e86e9082610441fb804e80bb221c0fd888a80b71f6c10287d10f661f5c1a289ad0c45016604c847102ca21c2005c00b00c5006600c800b0cb1013e00580de80870064067402180320082020c00b022900fe00c800b115d00f600c800b0bd100c600585e0804f07ac04440238032061c08f807e803300643b1401b84e2245a00cc75f099a1d2a005c00b0ef600c43d4801914421e9a00cc05900b600fc02e803d00820fec269878a802f0004143400b80b2016c01f805d007a01041fd84d90f1500260588206800f069c276400384f216bc1058273018a06ba000c0b50002008c0ce889e8003000403480090c96248c2af82a70ada001c005861f02e2248c1bf855f054e15b41af8009038a00640a985dd00461dac108807d00061a02005c0090032248c1bf855f054e15b41af81c502a601a400080070b8a191c2fb802301c618c410882cf0366097c1138681078a18ea003c023004e225c32586310abe0a9c2b38211043e09fc08984370236006c43f828d049616cc0b582cb02010006034864b0c62248c2af82a7042215b40058001086e046c00d80bf051a0694165820b0086005c456400192460dfc2af82a70ada0d7c00481c50032054c32582110b8a17843068629009e1a0400080b70006001c0b8828b051e0b4c08240038012248c1bf81c50abe0a9c2b6835f02a600642f086290b8a18343258211045a026c0828065028603c2000c55f04fe000402f80030eb612a4045404f80120064491837f0abe0a9c2b6835f038a054c2e2860d0bb2002c034864b042212742d9816b017e1a040d281850596187c28781710136103c21e810500be297a005c9230abe0a9c0348009004e18c4108821f0ece02dc438804f10fa002c1e182af01ce088c34085b700f6142a005c02710fa1d9c10f84df12460dfc2af82a70ada0d7c00481c50032054c32586310422214c21e8123023616dc28980dd02e2071400c864b0abe08b4340862907760ee4005404f804e10bc3b380b710e2087c26f892306fe157c153856d06be108400481c500d2038c00c81530c9618c4108804f142a17142ee85e10bb217dc30d8629110e05ec0a880910b6e03640be4069804e008c31882a7042201a444b87670f9202dc12e83cd012901a649182a704fe01a4039808d014e12a43ad80b6814f248c2af82a70ace15b409783c30c62029c3e0408d881601cc491855f054e01a42b6837f001223e404684db097e02ac21881790f8502ae31882a70f7a029e12e8095814e02aa046c92306fe102c039855f054e15b41af8009038a00640a9864b0c6208441e1808d0b82) (q (ReplayFast.packedGroup 6 0x109c00b800b03ba1ff4430888f00021a741e3401b80c2002c006849d0212001c00f802707ea077422c80050136085c249400d8012153400683df003621340108011007900861fa800b03ba15f4024802111c611640ed40218016077400f82cf0c6e1fe43e1824f0276030c11e80230c79006e1fc800904ce006c46d8852803716c429b892509bd0036013800d001607742d285b10b5e166c04d87f910f6217443e800700021b9c09f400d8012009c00581dd003605bc00380210fea1fcc3fe806309fe11c400683ff0f6a007c22c82cf03de016a010c16f000e0114004802700160774000868300420edc238802d10a203fc00680f8805b009c0b780070012008400581dd008a0004341833f002d008600581dd008a000431e816f000e212407f800d07fe1efc00f8555059e093c13c80f28037002401380170016077442687f910f6217400283b70136024400086831321002601380170032002c00183b1013601142d280090c6e07d443c84210191002600480030136169402283c30aa2065c0534009804e108c00384670036001c23380170846000c04d81fb0762006400581dd119a23e434e89b1044200243ff401b8006005c00c802100b9005e00581dd005a005c41a8003008a026c00d802f01c900b600b88350057000c014c0710135006e08481970f76006c00b88350006026c02285a5093e20dc203807303ce250c3f8401b802e20d4001809b11da007a00bc029106e04240148837000e006c0148837122e002c0ee87f1002e169404d80010dce18f40148837049601ec5154017801607743f88017005220dc48d82790029005e014883707ea006400581dd008a00341bd8147003e11d43f887bb059e093c00b402980160774014883b02de011400685b1028e08a41ff8007003e15543dd84750fe20b3c125800105ad00a601481c109be28840ea4029812a006400581dd003e00a41b8807f000e026c16785850dce000406a87f08053007c014800b03ba08543eb87bb018e094c0158027019a1a24321823f032620fa015c00b03ba009401a80068053002c0ee8215012a006451087bb10821c2c0638029004e009424f800701360b3c2c281330dd21b9c31f89651246192c12083e507760ee402081030c0e198c021819502e60c9c1488067020900a600581dd019a259437489271212001a011c001000a026a00cc00b03ba15342b28563004e009401e40118022042449387da80230424034400f8d060472005c00f0136000c0058a1e801f0eb40c6806d031d002e011800f0a3200a40158107021e042c279820d052e002c00882b508a1004621082a1000e2604008845b0152026a008c2bb08bd002e015809f07b60ca402a803b003200ac04f83d70046043c007810b041a0ffc4c080270016076428c801f000a001c2b08011013500ae00780291365004604c804b0021008e00780290046041c4d94023801e00a40118057010a027c4d9402380520ad40db8296801f00a4018802b0372002c27a802d053200cc00c802307aa0f5c19483690b8e01f419c81f30072003c24a85b109ad003e1cc815b001d008e00283ff07ea026c04880310056009c0058033003200b400f803f014601bc0f980070046012c026c0eb0131012e2ae83ff018e01943da402387fe0fd404d8091004e15740058023003d00fe1ff83f50136024401480310056009c2ae800b00660064016801f018603840ab85911166008e0118427029e1fe4107804a806700a40168299006200ac0db8421026a07942288057006600fc0518085018604b42c88023800e026c048800b004e1574014801f1166008c510804d0e021fd40318685009d01362ae820f00962184069885e80970edc34583e480471574130809908a6083c011403f806206e4019800f005200ac0db802d053204d402b836f08a201bc2e380b907a207cc01c815b013a125201cc2fd06021552019c029006200ac01381b703ca026c2ae802d053204d402b845108420a8427a800b003e01dc01980a500de171c05c83d103e600e446b805308a6012c107806a80730e4c0414033810e028a016c03109ea00ac0dc81b7020e027c0858057005a021401c845106d600ca01cc09f006206dc0838057010a06e4085802d09ea00ac1eb83db07fe0da4019c339073207cc24a402b837206dc015862d08aa00b41c7826c806300a4018809f053d00c6018803306e60d9427b403380520adc14b403181660f6a014c039021e009c08380a1013e0a5414982cb0016007c01882df0a7600cc04b803f144206ac059808d09ee00a41ed403f800e114c04c820f059900ce00284a7000e009c1658519006614a446b80590132114c2c383b7009900e601f8039004e0b2c005801f000a00c416e82df0136001c253808105420bd415b82f30f2a0d2c2aa891b01c20ffc24a80d100ea109c02840818016007c16f8039000a0b74018803f053a06dc27884f509e6020405180870112025c07040898806051c1948740810f0214070840303ae0062042c3f502d102062538027059602f42e380b900ae01d41c48393010211441e880838af61252040c37507a615ec24a85b105ed01d646b805308a6012c041809880a70ea41e7403f856601bc29d4039806208ec2238455056e06dc14e400b807e01d401c800a8033100c029400b8016021c04d400b8032) (ReplayFast.packedGroup 4 0x26a008c9150001003e00b83df000a000400182290032003c43e80911399003e00b80190bdd00360638132800b237400040038002237400080710136000c00b80051436011a004c07100010016000802b0002237400280010a9a0024049803c801300040148005002e214c4268013004e032c03c400586c6000600581dd0002009400980051442077c0724005801a0014004400d80020af400940098002005c04880090ffa134c3ff4009804a127c04d80070026005c00c800b03ba03b437385bd043a00da002c0010026062c26f40018a9a009c004800d093a00143f9800f0002119c084803c80030024006849d000a1fcc00780110212002400287f3013600040064011893a003c4288017003207ec2d28853021207d4003842112a1000600581dd00021a7424e800701fa288400a400f801607741088851002e006406b88490eca12ba002c0050a9a003c01e81910a9a003c01e80110036009c006809b084e1274048854d001e00f41b88017001607741db80f90d06259449180010d3e04441e3805f003a28843e8400f8036003401380170032002c0ee800f003e0b3c002809b042e1fd43fe80630bdd003e002801b0afa003424e800b03ba026c00785af04a9003e0068027002e00842698017001607743ff88630002003a010c027001a))) (q (ReplayFast.packedGroup 2 0x7741db8331004e09842698037003e0b3c0064011800a00040018271004a009c2cd83b712360262004c009001f00040018271122e0132004c001000608a41388017001607741ef83310022001c00782cb059e007c12280c307ce259437480090122001400080030452001c00b8019139a21f426680050342) (q (ReplayFast.packedGroup 1 0x60008842800b00044484003911200060008005002e087444740018002001411084d3002d0006004800f0002000c0088007000a08a400b80190016) (ReplayFast.packedGroup 0 0x256000c00084cd0009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2186812 : (runProg 6 (evenMask 217) (s2186812,get4 s2186812 0) p2186812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h64 h96 h100 h113 h117 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u49 := (R u113 Z2488 113)
  have u116 := (R u52 Z2647 52)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u114 := (R u121 (R u117 (R u113 Z2519 113) 117) 121)
  have u115 := (R u121 (R u117 (R u113 Z2525 113) 117) 121)
  have u97 := (R u121 (R u117 (R u113 Z2531 113) 117) 121)
  have u81 := (R u121 (R u117 (R u113 Z2532 113) 117) 121)
  have good : Claims4 f s2186812 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4060,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u96 Z1194 96),Z2262,Z3433⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4145,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1430,Z2415,Z3716⟩,⟨Z599,(R u96 Z1629 96),Z2768,Z3907⟩,⟨Z860,(R u7 Z1974 7),(R (R Z3232 u59 59) u64 64),Z3984⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4079,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1275,Z2329,Z3517⟩,⟨⟨(R u65 Z405 65),Z4167,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1481,Z2439,Z3762⟩,⟨(R u6 Z650 6),Z1707,Z2823,(R Z3926 u114 114)⟩,⟨(R u52 Z955 52),Z2022,(R u96 Z3300 96),(R Z4002 u114 114)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4109 u100 100),(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1348 u59 59),Z2357,Z3578⟩,⟨Z468,(R u96 Z1519 96),(R (R Z2566 u49 49) u58 58),Z3841⟩,⟨(R u7 Z697 7),(R u52 Z1805 52),(R Z2908 u116 116),Z3948⟩,⟨(R u6 Z1065 6),Z2086,Z3323,Z4023⟩⟩,⟨⟨⟨(R u7 Z293 7),(R Z4126 u115 115),(R u7 Z293 7),(R u7 Z293 7)⟩,(R u96 Z1402 96),Z2381,Z3635⟩,⟨Z525,(R u96 Z1565 96),(R u52 Z2661 52),Z3879⟩,⟨Z752,(R u70 Z1935 70),(R u57 Z3117 57),(R Z3966 u114 114)⟩,⟨(R u7 Z1122 7),(R (R Z2191 u44 44) u59 59),Z3378,(R Z4041 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4065 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u96 Z1204 96),(R Z2275 u100 100),Z3443⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4150 u114 114),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1445,Z2420,Z3724⟩,⟨Z616,(R u96 Z1637 96),(R u117 Z2781 117),Z3912⟩,⟨(R (R Z895 u81 81) u114 114),(R u71 Z1993 71),(R (R Z3258 u123 123) u125 125),Z3988⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4083 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1293 u58 58),Z2333,Z3524⟩,⟨Z425,Z1490,(R (R Z2461 u44 44) u64 64),Z3787⟩,⟨(R u70 Z667 70),(R (R (R Z1742 u97 97) u100 100) u114 114),(R u117 Z2835 117),Z3932⟩,⟨(R Z1000 u116 116),Z2040,(R u96 Z3305 96),Z4009⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4113,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1373 u123 123),Z2361,Z3589⟩,⟨Z490,Z1532,(R u52 Z2648 52),Z3860⟩,⟨(R u7 Z704 7),(R (R Z1875 u5 5) u53 53),(R u57 Z2928 57),Z3952⟩,⟨Z1079,(R (R Z2138 u44 44) u58 58),Z3331,Z4028⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4131,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u96 Z1408 96),Z2387,Z3661⟩,⟨Z533,(R u96 Z1570 96),(R u52 Z2665 52),Z3883⟩,⟨(R u96 Z781 96),(R u70 Z1944 70),(R (R Z3179 u58 58) u64 64),Z3972⟩,⟨(R u7 Z1130 7),(R (R Z2195 u44 44) u59 59),Z3385,Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4069,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u57 Z1223 57),Z2297,Z3469⟩,⟨⟨(R u1 Z373 1),(R Z4155 u115 115),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1454,Z2425,Z3739⟩,⟨(R Z627 u69 69),(R u1 Z1649 1),(R u117 Z2788 117),Z3918⟩,⟨Z903,(R u71 Z2000 71),(R (R Z3263 u123 123) u125 125),Z3994⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4088,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1318 u89 89) u122 122),Z2341,Z3564⟩,⟨Z437,(R Z1502 u32 32),Z2471,Z3824⟩,⟨(R u70 Z676 70),Z1754,(R u117 Z2846 117),Z3936⟩,⟨Z1004,(R u57 Z2070 57),(R u96 Z3309 96),Z4014⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4117 u115 115),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1379,Z2366,Z3596⟩,⟨Z500,Z1549,(R u52 Z2652 52),Z3864⟩,⟨(R u71 Z726 71),Z1905,(R (R (R Z3099 u116 116) u122 122) u123 123),Z3958⟩,⟨(R u70 Z1093 70),Z2156,Z3339,Z4032⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4136,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u96 Z1414 96),Z2394,Z3689⟩,⟨(R Z552 u44 44),Z1576,(R u117 (R u113 Z2733 113) 117),Z3897⟩,⟨(R u1 Z798 1),(R u70 Z1950 70),Z3198,Z3976⟩,⟨(R u71 Z1146 71),(R (R Z2222 u105 105) u123 123),Z3412,(R Z4051 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4074,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u57 Z1232 57),(R (R Z2323 u105 105) u125 125),Z3489⟩,⟨⟨(R u1 Z383 1),Z4163,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1477 u89 89) u125 125),Z2431,Z3756⟩,⟨(R u6 Z641 6),Z1695,Z2806,Z3922⟩,⟨Z929,Z2005,Z3296,Z3998⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4104 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1328,Z2346,Z3570⟩,⟨Z451,(R u96 Z1511 96),Z2487,Z3835⟩,⟨(R u7 Z688 7),(R (R (R Z1795 u97 97) u100 100) u115 115),(R u52 Z2865 52),Z3944⟩,⟨(R u117 Z1045 117),(R u57 Z2078 57),Z3318,Z4018⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4122,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1389,Z2371,Z3610⟩,⟨Z510,(R u96 Z1561 96),(R u52 Z2657 52),Z3874⟩,⟨(R u71 Z732 71),(R u6 Z1918 6),(R (R Z3104 u116 116) u122 122),Z3962⟩,⟨(R u70 Z1102 70),(R (R Z2167 u105 105) u122 122),Z3372,Z4037⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4140 u114 114),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u96 Z1419 96),Z2410,Z3708⟩,⟨Z579,(R u96 Z1621 96),Z2753,Z3903⟩,⟨Z847,(R u7 Z1965 7),(R (R Z3207 u122 122) u125 125),Z3980⟩,⟨(R u71 Z1156 71),Z2255,Z3422,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4061,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1196,Z2265,Z3434⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4146,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1431,Z2416,Z3718⟩,⟨(R Z601 u5 5),(R u96 Z1634 96),Z2770,Z3908⟩,⟨Z868,(R u7 Z1977 7),(R (R Z3233 u59 59) u64 64),Z3985⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4080,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1283,Z2330,Z3519⟩,⟨(R (R Z417 u89 89) u105 105),Z1486,(R (R Z2456 u44 44) u64 64),Z3763⟩,⟨(R u6 Z651 6),Z1710,Z2824,(R Z3927 u115 115)⟩,⟨(R u52 Z966 52),Z2025,Z3301,(R Z4003 u115 115)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z4110 u100 100),(R u6 Z259 6),(R u6 Z259 6)⟩,(R (R Z1370 u89 89) u123 123),Z2358,Z3579⟩,⟨Z474,(R u96 Z1520 96),(R u52 Z2600 52),Z3854⟩,⟨(R u7 Z700 7),(R u52 Z1811 52),Z2909,Z3949⟩,⟨(R u6 Z1067 6),Z2117,Z3324,Z4024⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4128,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1405,Z2382,Z3642⟩,⟨Z527,(R u96 Z1566 96),(R u52 Z2662 52),Z3880⟩,⟨(R Z760 u32 32),(R u70 Z1938 70),(R u57 Z3118 57),(R Z3967 u115 115)⟩,⟨(R u7 Z1124 7),(R Z2192 u44 44),Z3380,(R Z4042 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4066,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u96 Z1207 96),Z2276,Z3445⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4151 u114 114),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1450,Z2421,Z3733⟩,⟨Z618,(R u96 Z1638 96),(R u117 Z2782 117),(R Z3915 u100 100)⟩,⟨(R (R Z896 u81 81) u114 114),(R u71 Z1994 71),(R (R Z3259 u123 123) u125 125),(R Z3991 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4084 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1294 u58 58),Z2335,Z3531⟩,⟨Z431,Z1491,Z2465,Z3811⟩,⟨(R u70 Z668 70),Z1747,(R u117 Z2836 117),Z3933⟩,⟨(R Z1001 u116 116),Z2045,(R u96 Z3306 96),Z4010⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4114,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1375,Z2362,Z3591⟩,⟨Z493,Z1534,(R u52 Z2649 52),Z3861⟩,⟨(R u7 Z706 7),(R u117 Z1881 117),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),(R Z3955 u100 100)⟩,⟨(R u70 Z1086 70),(R (R Z2140 u44 44) u58 58),Z3333,Z4029⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4132,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1410,Z2388,Z3663⟩,⟨(R Z549 u44 44),Z1571,(R u52 Z2666 52),Z3884⟩,⟨(R u96 Z784 96),(R u70 Z1946 70),(R (R Z3180 u58 58) u64 64),Z3973⟩,⟨(R u71 Z1139 71),(R (R Z2217 u105 105) u123 123),Z3386,Z4047⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4070 u114 114),Z35,Z35⟩,(R u57 Z1226 57),Z2299,Z3470⟩,⟨⟨(R u1 Z376 1),(R Z4156 u115 115),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1457,Z2427,Z3742⟩,⟨Z633,(R u1 Z1653 1),Z2793,Z3919⟩,⟨Z907,(R u71 Z2002 71),Z3291,Z3995⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4089,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1319 u89 89) u122 122),Z2342,Z3566⟩,⟨Z440,(R u96 Z1508 96),Z2472,Z3829⟩,⟨(R u70 Z677 70),Z1760,(R u117 Z2847 117),Z3937⟩,⟨Z1009,(R u57 Z2072 57),(R u96 Z3310 96),Z4015⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4119,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1383,Z2367,Z3602⟩,⟨Z503,Z1550,(R u52 Z2653 52),Z3866⟩,⟨(R u71 Z727 71),(R u6 Z1909 6),(R (R (R Z3100 u116 116) u122 122) u123 123),Z3959⟩,⟨(R u70 Z1097 70),Z2158,Z3341,Z4033⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4137,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1416,Z2399,Z3696⟩,⟨(R Z553 u44 44),(R u96 Z1614 96),(R u117 (R u113 Z2739 113) 117),Z3898⟩,⟨(R u1 Z804 1),(R u70 Z1951 70),Z3204,Z3977⟩,⟨(R u71 Z1150 71),Z2250,Z3413,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4075,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u57 Z1234 57),(R (R Z2325 u105 105) u125 125),Z3491⟩,⟨⟨(R u1 Z386 1),Z4164,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1478 u125 125),Z2433,Z3758⟩,⟨(R u6 Z642 6),Z1698,Z2811,Z3923⟩,⟨(R (R Z947 u81 81) u115 115),Z2011,(R u96 Z3297 96),Z3999⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4105 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1344 u59 59),Z2348,Z3572⟩,⟨Z453,Z1516,(R u52 Z2553 52),Z3837⟩,⟨(R u7 Z691 7),(R (R (R Z1796 u97 97) u100 100) u115 115),(R Z2883 u64 64),Z3945⟩,⟨(R (R Z1051 u69 69) u81 81),(R u57 Z2080 57),Z3319,(R Z4020 u100 100)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4123,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1390,Z2372,Z3613⟩,⟨Z516,(R u96 Z1562 96),(R u52 Z2658 52),Z3875⟩,⟨Z735,(R u6 Z1921 6),(R u57 Z3106 57),Z3963⟩,⟨(R u70 Z1103 70),(R (R Z2168 u105 105) u122 122),Z3373,Z4038⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4141 u115 115),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u96 Z1420 96),Z2411,Z3710⟩,⟨Z580,(R u96 Z1624 96),Z2764,Z3904⟩,⟨Z854,(R u7 Z1967 7),(R (R Z3209 u122 122) u125 125),Z3981⟩,⟨Z1176,Z2256,Z3424,(R Z4056 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4062,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u96 Z1198 96),Z2268,Z3437⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z4147 u114 114) u115 115),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1434,Z2418,Z3719⟩,⟨(R Z602 u5 5),(R u96 Z1635 96),Z2771,Z3909⟩,⟨Z882,(R u7 Z1978 7),(R (R Z3234 u59 59) u64 64),Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4081,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1291 u58 58),Z2331,Z3521⟩,⟨Z421,Z1487,(R (R Z2458 u44 44) u64 64),Z3775⟩,⟨Z656,Z1716,(R Z2829 u53 53),(R Z3928 u115 115)⟩,⟨Z972,Z2028,(R u96 Z3303 96),(R Z4004 u115 115)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4111 u100 100),(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R Z1371 u89 89) u123 123),Z2359,Z3581⟩,⟨Z477,(R u96 Z1522 96),(R u52 Z2604 52),Z3858⟩,⟨(R u7 Z701 7),Z1812,(R Z2910 u116 116),Z3950⟩,⟨(R u6 Z1076 6),Z2124,Z3325,(R Z4025 u114 114)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4129,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u96 Z1406 96),Z2383,Z3654⟩,⟨Z528,(R u96 Z1567 96),(R u52 Z2663 52),Z3881⟩,⟨(R u96 Z771 96),(R u70 Z1940 70),(R u57 Z3124 57),(R Z3968 u115 115)⟩,⟨(R u7 Z1126 7),(R (R Z2193 u44 44) u59 59),Z3382,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4067,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1212,Z2280,Z3446⟩,⟨⟨Z368,(R Z4152 u114 114),Z368,Z368⟩,Z1451,Z2422,Z3735⟩,⟨Z622,(R u96 Z1639 96),(R u117 Z2783 117),(R Z3916 u100 100)⟩,⟨Z898,(R u71 Z1997 71),(R (R Z3260 u123 123) u125 125),(R Z3992 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4086,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1295 u58 58),Z2339,Z3545⟩,⟨Z433,Z1499,Z2468,Z3816⟩,⟨(R u70 Z673 70),Z1748,Z2840,Z3934⟩,⟨(R Z1002 u116 116),(R Z2059 u100 100),Z3307,Z4011⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4115,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1377,Z2363,Z3593⟩,⟨Z495,Z1545,(R u52 Z2650 52),Z3862⟩,⟨(R u71 Z721 71),(R u117 Z1886 117),Z3052,(R Z3956 u100 100)⟩,⟨(R u70 Z1089 70),(R (R Z2141 u44 44) u58 58),Z3335,Z4030⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4133 u114 114),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1411,Z2390,Z3665⟩,⟨(R Z550 u44 44),Z1573,(R u52 Z2667 52),Z3885⟩,⟨Z787,(R u70 Z1947 70),(R (R Z3181 u58 58) u64 64),Z3974⟩,⟨(R u71 Z1142 71),(R (R Z2219 u105 105) u123 123),Z3388,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4071 u115 115),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u57 Z1229 57),Z2306,Z3472⟩,⟨⟨(R u1 Z377 1),(R Z4157 u115 115),(R u1 Z377 1),(R u1 Z377 1)⟩,Z1468,Z2429,Z3746⟩,⟨(R u6 Z635 6),(R u1 Z1655 1),Z2794,Z3920⟩,⟨Z913,(R u71 Z2003 71),(R u96 Z3294 96),Z3996⟩⟩,⟨⟨⟨Z161,(R Z4102 u100 100),Z161,Z161⟩,(R (R Z1320 u89 89) u122 122),Z2343,Z3568⟩,⟨Z442,(R u96 Z1509 96),Z2479,Z3830⟩,⟨(R u70 Z679 70),Z1763,(R Z2857 u115 115),Z3938⟩,⟨(R (R Z1027 u5 5) u53 53),(R u57 Z2074 57),Z3311,Z4016⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4120,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1384,Z2368,Z3603⟩,⟨Z504,Z1553,(R u52 Z2655 52),Z3868⟩,⟨(R u71 Z729 71),(R u6 Z1912 6),(R (R Z3101 u122 122) u123 123),Z3960⟩,⟨(R u70 Z1099 70),(R (R Z2164 u105 105) u122 122),Z3351,Z4034⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4138,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1417,Z2401,Z3697⟩,⟨Z574,(R u96 Z1617 96),(R u117 (R u113 Z2745 113) 117),Z3901⟩,⟨(R Z814 u49 49),Z1952,(R (R Z3205 u122 122) u125 125),Z3978⟩,⟨(R u71 Z1153 71),Z2252,Z3415,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4076,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u57 Z1235 57),(R (R Z2327 u105 105) u125 125),Z3495⟩,⟨⟨(R u65 Z396 65),Z4165,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1479 u89 89) u125 125),Z2435,Z3759⟩,⟨(R u6 Z644 6),Z1701,Z2814,Z3924⟩,⟨(R (R Z950 u81 81) u115 115),Z2016,Z3298,Z4000⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z4106 u100 100) u114 114),(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1345 u59 59),Z2351,Z3574⟩,⟨Z454,Z1517,(R u52 Z2554 52),Z3839⟩,⟨(R u7 Z694 7),Z1800,(R Z2906 u116 116),Z3946⟩,⟨Z1057,(R u57 Z2081 57),Z3320,Z4021⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4124,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1391,Z2374,Z3620⟩,⟨Z519,(R u96 Z1563 96),(R u52 Z2659 52),Z3876⟩,⟨Z739,(R u6 Z1924 6),(R u57 Z3111 57),Z3964⟩,⟨Z1105,(R Z2169 u122 122),Z3375,Z4039⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4143,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1421,Z2412,Z3713⟩,⟨Z590,(R u96 Z1625 96),Z2766,Z3905⟩,⟨Z856,(R u7 Z1968 7),Z3211,Z3982⟩,⟨(R Z1187 u32 32),Z2259,Z3425,(R Z4057 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4063,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u96 Z1200 96),(R Z2271 u100 100),Z3441⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4149 u114 114),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1440,Z2419,Z3722⟩,⟨Z612,(R u96 Z1636 96),(R Z2776 u53 53),Z3910⟩,⟨(R (R Z894 u81 81) u114 114),(R u71 Z1988 71),(R Z3237 u59 59),Z3987⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4082,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1292 u58 58),Z2332,Z3522⟩,⟨Z424,Z1488,(R (R Z2460 u44 44) u64 64),Z3780⟩,⟨(R u70 Z664 70),Z1718,(R u117 Z2834 117),Z3931⟩,⟨Z998,Z2034,Z3304,Z4007⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4112 u100 100),(R u6 Z262 6),(R u6 Z262 6)⟩,(R (R Z1372 u89 89) u123 123),Z2360,Z3585⟩,⟨Z484,(R u96 Z1523 96),(R (R Z2620 u49 49) u59 59),Z3859⟩,⟨(R u7 Z703 7),(R Z1821 u44 44),(R Z2911 u116 116),Z3951⟩,⟨(R u6 Z1077 6),Z2135,Z3328,(R Z4026 u115 115)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4130,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u96 Z1407 96),Z2385,Z3656⟩,⟨Z530,(R u96 Z1569 96),(R u52 Z2664 52),Z3882⟩,⟨(R u96 Z775 96),(R u70 Z1941 70),Z3158,Z3971⟩,⟨(R u7 Z1129 7),(R (R Z2194 u44 44) u59 59),Z3384,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4068,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1220 57),Z2283,Z3454⟩,⟨⟨(R u1 Z370 1),(R Z4154 u115 115),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1453,Z2424,Z3737⟩,⟨Z625,(R u1 Z1644 1),(R u117 Z2787 117),Z3917⟩,⟨Z900,(R u71 Z1999 71),(R Z3261 u125 125),Z3993⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4087,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1317 u89 89) u122 122),Z2340,Z3563⟩,⟨Z434,Z1500,Z2470,Z3823⟩,⟨(R u70 Z674 70),Z1751,Z2841,Z3935⟩,⟨(R Z1003 u116 116),(R u57 Z2067 57),(R u96 Z3308 96),Z4013⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4116 u114 114),(R u70 Z275 70),(R u70 Z275 70)⟩,Z1378,Z2365,Z3595⟩,⟨Z496,Z1547,(R u52 Z2651 52),Z3863⟩,⟨(R u71 Z723 71),(R u117 Z1892 117),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3957⟩,⟨(R u70 Z1091 70),(R (R Z2143 u44 44) u58 58),Z3337,Z4031⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4134 u115 115),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u96 Z1412 96),Z2392,Z3666⟩,⟨(R Z551 u44 44),Z1575,(R u117 (R u113 Z2732 113) 117),Z3886⟩,⟨(R u1 Z795 1),(R u70 Z1949 70),(R Z3183 u58 58),Z3975⟩,⟨(R u71 Z1144 71),(R (R Z2220 u105 105) u123 123),Z3390,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4073,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u57 Z1231 57),Z2317,Z3477⟩,⟨⟨(R u1 Z379 1),Z4162,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1476 u89 89) u125 125),Z2430,Z3749⟩,⟨(R u6 Z638 6),Z1693,(R Z2805 u114 114),Z3921⟩,⟨Z916,(R u71 Z2004 71),Z3295,Z3997⟩⟩,⟨⟨⟨Z163,(R Z4103 u100 100),Z163,Z163⟩,Z1322,Z2345,Z3569⟩,⟨Z443,(R u96 Z1510 96),Z2485,Z3833⟩,⟨Z686,Z1769,Z2859,Z3943⟩,⟨(R u117 Z1039 117),(R u57 Z2076 57),Z3317,Z4017⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4121,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1385,Z2369,Z3606⟩,⟨Z507,(R Z1555 u32 32),(R u52 Z2656 52),Z3873⟩,⟨(R u71 Z730 71),(R u6 Z1915 6),(R (R (R Z3102 u116 116) u122 122) u123 123),Z3961⟩,⟨(R u70 Z1100 70),(R (R Z2166 u105 105) u122 122),Z3353,(R Z4036 u100 100)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4139,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u96 Z1418 96),Z2409,Z3707⟩,⟨Z577,(R u96 Z1619 96),(R (R u117 Z2750 117) u125 125),Z3902⟩,⟨Z845,(R u7 Z1962 7),(R (R Z3206 u122 122) u125 125),Z3979⟩,⟨(R u71 Z1155 71),Z2253,Z3417,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4078 u100 100),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1269,(R (R Z2328 u105 105) u125 125),Z3512⟩,⟨⟨(R u65 Z399 65),Z4166,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1480 u89 89) u125 125),Z2437,Z3760⟩,⟨(R u6 Z647 6),Z1704,Z2815,(R Z3925 u114 114)⟩,⟨Z951,Z2019,(R u96 Z3299 96),(R Z4001 u114 114)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z4107 u100 100) u115 115),(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1346 u59 59),Z2356,Z3575⟩,⟨Z457,(R u96 Z1518 96),Z2560,Z3840⟩,⟨(R u7 Z695 7),Z1803,(R Z2907 u116 116),Z3947⟩,⟨(R u6 Z1063 6),(R u57 Z2083 57),Z3321,Z4022⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z4125 u114 114),(R u7 Z292 7),(R u7 Z292 7)⟩,(R Z1400 u32 32),Z2379,Z3632⟩,⟨Z521,(R u96 Z1564 96),(R u52 Z2660 52),Z3878⟩,⟨Z746,(R u6 Z1925 6),(R u57 Z3112 57),(R Z3965 u114 114)⟩,⟨(R u7 Z1120 7),Z2170,Z3376,Z4040⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4144,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1428,Z2413,Z3715⟩,⟨Z596,(R u96 Z1627 96),Z2767,Z3906⟩,⟨Z858,(R u7 Z1971 7),Z3231,Z3983⟩,⟨(R u96 Z1191 96),Z2261,Z3427,Z4059⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2186812 ok2186812)
