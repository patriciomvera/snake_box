import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2472537 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1761463) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 138548666662936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570810925) (lf 14698586317)) (node (node (lf 1433735) (lf 3277077) (lf 1433735) (lf 1433735)) (node (lf 10994736881380318609451) (lf 16644571200) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 7121298999747529801888) (lf 6913040483)) (node (node (lf 118207768879251) (lf 3309933) (lf 118207768879251) (lf 118207768879251)) (lf 62126769446953) (lf 58829979623499) (lf 1080992019110461608)) (node (node (lf 1286293) (lf 14630469639) (lf 1286293) (lf 1286293)) (lf 35737953558569) (lf 132506252353743) (lf 9298240007367613317292))) (node (node (node (lf 73733) (lf 1024060) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 100067638165556) (lf 1368103) (lf 1368103)) (lf 139101174472861) (lf 1135026967093543068)) (node (node (lf 1543675923) (lf 3211559) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 126458065109076) (lf 3020251173) (lf 3020251173)) (lf 3615931174303144902723) (lf 486445941139456036)) (node (node (lf 252219172996677640) (lf 12080685108) (lf 252219172996677640) (lf 252219172996677640)) (lf 3691421747) (lf 1053955576194228418) (lf 131407411765419)) (node (node (lf 14966579351) (lf 10201735192) (lf 14966579351) (lf 14966579351)) (lf 136902151184567) (lf 46734814781461) (lf 132507192090831))) (node (node (node (lf 1122313) (lf 141303956119745) (lf 1122313) (lf 1122313)) (node (lf 6715398561535624495238) (lf 12214403126) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4362592303) (lf 105784551419033653416149022)) (node (node (lf 46731190542357) (lf 3277107) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992677) (lf 128657491050586) (lf 12684992677) (lf 12684992677)) (lf 125907840311491) (lf 56631493189671)) (node (node (lf 50031738740763) (lf 15033475168) (lf 50031738740763) (lf 50031738740763)) (lf 33538930286629) (lf 15906513101) (lf 68727060930661)) (node (node (lf 123705863954585) (lf 14362484822) (lf 123705863954585) (lf 123705863954585)) (lf 9150449853405433594008) (lf 51682885550102) (lf 508967238012370992))) (node (node (node (lf 1417373) (lf 3211529) (lf 1417373) (lf 1417373)) (node (lf 128105521225897) (lf 123157785346106) (lf 128105521225897) (lf 128105521225897)) (lf 864796144299262110) (lf 53332622835744)) (node (node (lf 6641530511650192507012) (lf 3342667) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 131956831289446) (lf 16040468655) (lf 16040468655)) (lf 98531217785703672605851654) (lf 62129454227497)) (node (node (lf 981886983818403986) (lf 11274616839) (lf 981886983818403986) (lf 981886983818403986)) (lf 103366241058964) (lf 13893198023) (lf 130307900350669)) (node (node (lf 3422904355) (lf 16912621692) (lf 3422904355) (lf 3422904355)) (lf 104466155389082) (lf 1117015867454554264) (lf 132506789224625)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249018041) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499043) (lf 105564391079976) (lf 99517413499043) (lf 99517413499043)) (lf 106115557187757) (lf 16980336797)) (node (node (lf 1695919) (lf 3227927) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 14630469704) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933327044768) (lf 7181492323)) (node (node (lf 100615985488019) (lf 3187075) (lf 100615985488019) (lf 100615985488019)) (lf 132503030849709) (lf 12175256455500821782594) (lf 61030211084363)) (node (node (lf 2214846487) (lf 15301640199) (lf 2214846487) (lf 2214846487)) (lf 35737953542169) (lf 1080987069898653840) (lf 7584211047))) (node (node (node (lf 1122437) (lf 17249050813) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 116560312827956) (lf 56628003282983) (lf 56628003282983)) (lf 9298023808194401697964) (lf 53332690034767)) (node (node (lf 1812127763) (lf 3162411) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 138552693194836) (lf 7315267629) (lf 7315267629)) (lf 111063963566275) (lf 130307766132933)) (node (node (lf 119307817394325) (lf 12483338298) (lf 119307817394325) (lf 119307817394325)) (lf 3959873587) (lf 5167996997) (lf 129758144315562)) (node (node (lf 35736342749209) (lf 12080783412) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703145) (lf 46734747664404) (lf 131407411994831))) (node (node (node (lf 684626317392527492) (lf 1157563658807279808) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8486322024707295297670) (lf 123157516910646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4228341791) (lf 123710025162959)) (node (node (lf 83418980732527781374738436) (lf 3277117) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 125359358771296) (lf 1433647) (lf 1433647)) (lf 1026932878448541828) (lf 495453140528185382)) (node (node (lf 87421711769747) (lf 15436128358) (lf 87421711769747) (lf 87421711769747)) (lf 270246767524986916) (lf 1695823) (lf 68727060930605)) (node (node (lf 123708011454621) (lf 15033573472) (lf 123708011454621) (lf 123708011454621)) (lf 2287666513556575436826) (lf 123709622509781) (lf 132507192107217))) (node (node (node (lf 253969) (lf 3244301) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 131953878499386) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738222010401) (lf 17248821471)) (node (node (lf 30238247673875) (lf 3342673) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226791) (lf 16644915306) (lf 12819226791) (lf 12819226791)) (lf 1035945575395639430) (lf 13282160193960214593576)) (node (node (lf 4093878299) (lf 12214255623) (lf 4093878299) (lf 4093878299)) (lf 279253966913945638) (lf 16040845519) (lf 139104396091621)) (node (node (lf 11476967587) (lf 102264782405656) (lf 11476967587) (lf 11476967587)) (lf 35738222026781) (lf 51683154083866) (lf 9445818464107209818288)))) (node (node (node (node (lf 1204359) (lf 141303956185305) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 119858042454056) (lf 125905692598437) (lf 125905692598437)) (lf 103916399665309) (lf 16980385997)) (node (node (lf 270353) (lf 3244315) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 15704342600) (lf 129205167055019) (lf 129205167055019)) (lf 5033730115) (lf 7181459491)) (node (node (lf 7896026205551489900678) (lf 1187845) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106114751766697) (lf 129206509478091) (lf 58830516477995)) (node (node (lf 10805829787) (lf 15704342535) (lf 10805829787) (lf 10805829787)) (lf 11511056563710617518104) (lf 5704933395) (lf 7584210991))) (node (node (node (lf 73735) (lf 141304224751857) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 125356405981236) (lf 56628540137507) (lf 56628540137507)) (lf 9298023808193998979228) (lf 53332690001951)) (node (node (lf 10403094675) (lf 3309867) (lf 10403094675) (lf 10403094675)) (node (lf 3984766962290204688420) (lf 126458199326806) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 55531042021443) (lf 129757943210148)) (node (node (lf 7969822190145161576596) (lf 1089608) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959840787) (lf 7315497029) (lf 68727060930667)) (node (node (lf 53328528777241) (lf 12483436602) (lf 53328528777241) (lf 53328528777241)) (lf 136901614280873) (lf 14295802005) (lf 1080995317645164718))) (node (node (node (lf 630801) (lf 3195139) (lf 630801) (lf 630801)) (node (lf 31339370061861) (lf 131953610063926) (lf 31339370061861) (lf 31339370061861)) (lf 106115691405487) (lf 1008928926708908190)) (node (node (lf 117108257235091) (lf 3227973) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 16644833376) (lf 3154468903) (lf 3154468903)) (lf 47833655337027) (lf 1908841)) (node (node (lf 120409073885339) (lf 16107217008) (lf 120409073885339) (lf 120409073885339)) (lf 270246767524872212) (lf 5302214727) (lf 110016824881924623630434348)) (node (node (lf 8265006124671490523280) (lf 15436226662) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 279255615845777434) (lf 123709622509721) (lf 132507192074417))) (node (node (node (lf 385055) (lf 3162383) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 116561118134336) (lf 1400875) (lf 1400875)) (lf 292768064666468384) (lf 123710025113761)) (node (node (lf 47832447000599) (lf 3309923) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 16913465468) (lf 1450033) (lf 1450033)) (lf 57729796874311) (lf 136905372803303)) (node (node (lf 10805813403) (lf 12885426183) (lf 10805813403) (lf 10805813403)) (lf 279253416822489110) (lf 62127843434569) (lf 139104396091565)) (node (node (lf 29139809902627) (lf 117657945423896) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860085) (lf 14967070923) (lf 811059)))) (node (node (node (node (lf 1597587) (lf 1153058409375531192) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 128654135607336) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557138605) (lf 1135030266031145164)) (node (node (lf 1319057) (lf 3277089) (lf 1319057) (lf 1319057)) (node (lf 1053944578930204834) (lf 117661971955796) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5570617411) (lf 59930162520101)) (node (node (lf 31338296188951) (lf 10201636888) (lf 31338296188951) (lf 31338296188951)) (lf 7084346957107568115856) (lf 129206509461699) (lf 495454789460115498)) (node (node (lf 10671579287) (lf 2031623) (lf 10671579287) (lf 10671579287)) (lf 101717107974297) (lf 6107586627) (lf 7449960495))) (node (node (node (lf 1122439) (lf 141304224686273) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 16644472884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4362592315) (lf 6376087631)) (node (node (lf 29138736029715) (lf 3260721) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 138552827412566) (lf 15906218155) (lf 15906218155)) (lf 55531042086981) (lf 1892455)) (node (node (lf 1269787) (lf 14362386518) (lf 1269787) (lf 1269787)) (lf 31339638579221) (lf 1679563) (lf 59930565189709)) (node (node (lf 87046200935750735069642768) (lf 1187912) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 136902151184537) (lf 47834326425623) (lf 62129722695729))) (node (node (node (lf 1417361) (lf 3293443) (lf 1417361) (lf 1417361)) (node (lf 3837174991453258285064) (lf 12482838586) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 105015911309487) (lf 53332689952801)) (node (node (lf 99516339658901) (lf 3342663) (lf 99516339658901) (lf 99516339658901)) (node (lf 4058562945784431853606) (lf 131956697071716) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 56630687899719) (lf 62129454243913)) (node (node (lf 120409073868947) (lf 16912523388) (lf 120409073868947) (lf 120409073868947)) (lf 103915996881045) (lf 14027448523) (lf 139104396091627)) (node (node (lf 6644080675) (lf 16107315312) (lf 6644080675) (lf 6644080675)) (lf 104466222637226) (lf 136903762026649) (lf 132507057856689))) (node (node (node (lf 1302673) (lf 3326223) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 125357211287616) (lf 58827831894059) (lf 58827831894059)) (lf 106115691389105) (lf 17248821457)) (node (node (lf 84022336846697872777953286) (lf 3342697) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 62126769446959) (lf 468418346611163144) (lf 132506789388457)) (node (node (lf 10805813397) (lf 14227767303) (lf 10805813397) (lf 10805813397)) (lf 1515577) (lf 62128917192781) (lf 9298240007368016167084)) (node (node (lf 55528357437477) (lf 126454038577176) (lf 55528357437477) (lf 55528357437477)) (lf 35738221977629) (lf 15101288661) (lf 2040023))))) (node (node (node (node (node (lf 286739) (lf 136354878636214) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 98967321215016) (lf 95119098552483) (lf 95119098552483)) (lf 68723570810909) (lf 16980336853)) (node (node (lf 1695879) (lf 3326229) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 138551351017536) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545776) (lf 7181475939)) (node (node (lf 100615985504407) (lf 3342701) (lf 100615985504407) (lf 100615985504407)) (lf 91880723694654925561987088) (lf 58829174300739) (lf 1117020816129425576)) (node (node (lf 1548445) (lf 14630838362) (lf 1548445) (lf 1548445)) (lf 35737953558553) (lf 132506252353741) (lf 1957999))) (node (node (node (lf 172037) (lf 8389492796) (lf 172037) (lf 172037)) (node (lf 30239321546787) (lf 102266661453876) (lf 30239321546787) (lf 30239321546787)) (lf 139100905971885) (lf 1135030265628426396)) (node (node (lf 1812111379) (lf 3227943) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 128657088397396) (lf 7315234859) (lf 7315234859)) (lf 13356277955) (lf 468429893160960036)) (node (node (lf 88520954929301) (lf 12214255621) (lf 88520954929301) (lf 88520954929301)) (lf 3959857203) (lf 1053962173398221003) (lf 130857723322570)) (node (node (lf 14966841503) (lf 11274616849) (lf 14966841503) (lf 14966841503)) (lf 101717107875993) (lf 5704925252) (lf 132507192090799))) (node (node (node (lf 40134926082057) (lf 141303419248833) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486285992611741450374) (lf 116560447045686) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4362592287) (lf 123710025195735)) (node (node (lf 46732801155093) (lf 3211577) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218149) (lf 131956025983066) (lf 15906218149) (lf 15906218149)) (lf 125908377182403) (lf 495453140528414790)) (node (node (lf 50031738707987) (lf 15301640197) (lf 50031738707987) (lf 50031738707987)) (lf 33538930286613) (lf 1679557) (lf 62129722662989)) (node (node (lf 123708011454623) (lf 14630469649) (lf 123708011454623) (lf 123708011454623)) (lf 9150418326558640242840) (lf 423386199232135190) (lf 508966138500743216))) (node (node (node (lf 1679517) (lf 3326217) (lf 1679517) (lf 1679517)) (node (lf 128104984289417) (lf 125356808634426) (lf 128104984289417) (lf 128104984289417)) (lf 864796144030826654) (lf 6510215200)) (node (node (lf 7822122132367603810436) (lf 3178833) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 16644882534) (lf 11745452199) (lf 11745452199)) (lf 118211393151171) (lf 57731139051561)) (node (node (lf 1286173) (lf 11275395112) (lf 1286173) (lf 1286173)) (lf 846777897163456660) (lf 14966972619) (lf 130307900350637)) (node (node (lf 6644129827) (lf 92369177608216) (lf 6644129827) (lf 6644129827)) (lf 1548349) (lf 1794139) (lf 9445818464107210014928)))) (node (node (node (node (lf 1204357) (lf 16712016089) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 11274879016) (lf 125905692565667) (lf 125905692565667)) (lf 106115557187741) (lf 15101239501)) (node (node (lf 927837191354318982) (lf 3277079) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 15033172040) (lf 129205167038635) (lf 129205167038635)) (lf 9445602263833815416992) (lf 6913024067)) (node (node (lf 118208171532435) (lf 3219847) (lf 118208171532435) (lf 118208171532435)) (lf 106114751783081) (lf 12175328513094859710530) (lf 59930565173323)) (node (node (lf 2080595991) (lf 15301927012) (lf 2080595991) (lf 2080595991)) (lf 31339638497305) (lf 5839167571) (lf 62129856897103))) (node (node (node (lf 1220741) (lf 16980484285) (lf 1220741) (lf 1220741)) (node (lf 56628540153895) (lf 117659824472116) (lf 56628540153895) (lf 56628540153895)) (lf 9298023808194401697948) (lf 6510338139)) (node (node (lf 3422740499) (lf 3195179) (lf 3422740499) (lf 3422740499)) (node (lf 4094009381) (lf 119861129461846) (lf 4094009381) (lf 4094009381)) (lf 1613893) (lf 130307766132901)) (node (node (lf 119309428007061) (lf 12885426181) (lf 119309428007061) (lf 119309428007061)) (lf 3691405347) (lf 7315497035) (lf 130857655943338)) (node (node (lf 53328528793625) (lf 12214255633) (lf 53328528793625) (lf 53328528793625)) (lf 106115288703129) (lf 46734747664404) (lf 131407411994799))) (node (node (node (lf 756683911430455428) (lf 1157561459784024256) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1384489) (lf 125356540198966) (lf 1384489) (lf 1384489)) (lf 4228309039) (lf 123710025162911)) (node (node (lf 83418980840616371454885892) (lf 3350935) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288719403) (lf 126458870415456) (lf 3288719403) (lf 3288719403)) (lf 8412670172895966150788) (lf 495452590436827174)) (node (node (lf 102815008792731) (lf 15704342533) (lf 102815008792731) (lf 102815008792731)) (lf 270246767524986900) (lf 5436465227) (lf 68726792429645)) (node (node (lf 123708011454617) (lf 15301640209) (lf 123708011454617) (lf 123708011454617)) (lf 279256166205636650) (lf 136903762043093) (lf 132507192107185))) (node (node (node (lf 385041) (lf 3260685) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 16644522042) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35737953509409) (lf 15101321377)) (node (node (lf 47830433718291) (lf 3277139) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452263) (lf 138554169589866) (lf 16040452263) (lf 16040452263)) (lf 1035945575865442438) (lf 132506789404901)) (node (node (lf 2214830101) (lf 12214919222) (lf 2214830101) (lf 2214830101)) (lf 279253966913945622) (lf 8781650092566125297862) (lf 132507057823949)) (node (node (lf 11476983971) (lf 105563317338136) (lf 11476983971) (lf 11476983971)) (lf 68723839311931) (lf 51683154018330) (lf 9445818464106941382832)))) (node (node (node (node (lf 1335431) (lf 141303956185273) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 123156577386536) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021045) (lf 16980385949)) (node (node (lf 401425) (lf 3277083) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 16107044936) (lf 129205167022243) (lf 129205167022243)) (lf 5570601027) (lf 106993846205060452603936802)) (node (node (lf 7896026205551422750854) (lf 1089553) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 132503030833321) (lf 129206375243971) (lf 495455339820105802)) (node (node (lf 10805829783) (lf 15704580202) (lf 10805829783) (lf 10805829783)) (lf 11511056563710483300376) (lf 6107619411) (lf 7449960551))) (node (node (node (lf 188423) (lf 141304224751841) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 126455917625396) (lf 56628540203047) (lf 56628540203047)) (lf 1564735) (lf 6510338127)) (node (node (lf 10403111059) (lf 3178801) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 128657222615126) (lf 11879686315) (lf 11879686315)) (lf 46734412161093) (lf 127558718357668)) (node (node (lf 7969822186296669536392) (lf 14227767301) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 92484965266054652776169490) (lf 486432745389113412) (lf 62129722712141)) (node (node (lf 53330676293661) (lf 12885426193) (lf 53330676293661) (lf 53330676293661)) (lf 136901614280857) (lf 118761551593620) (lf 1076488969238724782))) (node (node (node (lf 630813) (lf 3219847) (lf 630813) (lf 630813)) (node (lf 57727649128485) (lf 16644489270) (lf 57727649128485) (lf 57727649128485)) (lf 106115691405471) (lf 1008928926440472734)) (node (node (lf 99516339626131) (lf 3342661) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 138553498501216) (lf 4228243495) (lf 4228243495)) (lf 56629748359235) (lf 62129454243941)) (node (node (lf 102815008776339) (lf 2031621) (lf 102815008776339) (lf 102815008776339)) (lf 103916265447589) (lf 6375989319) (lf 110016824868412175078228012)) (node (node (lf 1335331) (lf 15704342545) (lf 1335331) (lf 1335331)) (lf 105016045559979) (lf 136903762043033) (lf 141303419363537))) (node (node (node (lf 647199) (lf 3211535) (lf 647199) (lf 647199)) (node (lf 58827026571307) (lf 117660629778496) (lf 58827026571307) (lf 58827026571307)) (lf 292768064398032928) (lf 141302345490593)) (node (node (lf 30238650327059) (lf 3342691) (lf 30238650327059) (lf 30238650327059)) (lf 26941189365801) (lf 44535120437257) (lf 132506789404841)) (node (node (lf 10537361557) (lf 12886007872) (lf 10537361557) (lf 10537361557)) (lf 12819308727) (lf 62128917192783) (lf 139104127590605)) (node (node (lf 55528088969251) (lf 119856968712216) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860077) (lf 14967070875) (lf 679987)))) (node (node (node (node (lf 1597603) (lf 2072701) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 131952670539816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557138589) (lf 1008926177527169180)) (node (node (lf 1450129) (lf 3178789) (lf 1450129) (lf 1450129)) (node (lf 1053944579064422562) (lf 119860995244116) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6644359235) (lf 55531981545509)) (node (node (lf 252219172996694036) (lf 11274616837) (lf 252219172996694036) (lf 252219172996694036)) (lf 8855234388183685070992) (lf 129207314800843) (lf 131407546245323)) (node (node (lf 12819095707) (lf 2031751) (lf 12819095707) (lf 12819095707)) (lf 136901614297269) (lf 6107586579) (lf 7449927759))) (node (node (node (lf 1237127) (lf 141304224555201) (lf 1237127) (lf 1237127)) (node (lf 96218610196643) (lf 138550545711156) (lf 96218610196643) (lf 96218610196643)) (lf 35738356211759) (lf 6376087583)) (node (node (lf 46730922074131) (lf 3309873) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686309) (lf 123159932829786) (lf 11879686309) (lf 11879686309)) (lf 97926090784102505085681668) (lf 57731273482311)) (node (node (lf 32437673631771) (lf 14630469637) (lf 32437673631771) (lf 32437673631771)) (lf 33538661834789) (lf 15906480331) (lf 59930565189677)) (node (node (lf 106113677910173) (lf 14227767313) (lf 106113677910173) (lf 106113677910173)) (lf 136901614182553) (lf 51682885648454) (lf 508967238281003088))) (node (node (node (lf 1679505) (lf 3326211) (lf 1679505) (lf 1679505)) (node (lf 3837174995301750325256) (lf 116560715481146) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 105015911309471) (lf 6510329936)) (node (node (lf 117108525703317) (lf 3162443) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 16644866148) (lf 11879702699) (lf 11879702699)) (lf 56630687883331) (lf 62129454243881)) (node (node (lf 837756402579759250) (lf 1187847) (lf 837756402579759250) (lf 837756402579759250)) (lf 103366442524836) (lf 14027448519) (lf 132507057873101)) (node (node (lf 2886000675) (lf 2031633) (lf 2886000675) (lf 2886000675)) (lf 104466222637210) (lf 136904298930329) (lf 141303419347121))) (node (node (node (lf 1433745) (lf 3178773) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 126456722931776) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744825) (lf 15101206689)) (node (node (lf 84023517438318590189256710) (lf 3178861) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737416605737) (lf 468418346611146760) (lf 136904835899561)) (node (node (lf 12684894365) (lf 14228185172) (lf 12684894365) (lf 12684894365)) (lf 35737953558581) (lf 62128917192777) (lf 8855504637150434525356)) (node (node (lf 55528894308389) (lf 128653061865496) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311925) (lf 15101288653) (lf 2039991))))) (node (node (node (node (node (lf 548883) (lf 17249018089) (lf 548883) (lf 548883)) (node (lf 99517145063587) (lf 100066832859176) (lf 99517145063587) (lf 99517145063587)) (lf 95507501207548606221221916) (lf 14698586269)) (node (node (lf 1433759) (lf 3162391) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 14227767368) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595545760) (lf 6778806339)) (node (node (lf 118208171548823) (lf 3285391) (lf 118208171548823) (lf 118208171548823)) (lf 91882494582086001678942224) (lf 58829979639883) (lf 1117024664621465768)) (node (node (lf 1302559) (lf 15033171975) (lf 1302559) (lf 1302559)) (lf 31339772715033) (lf 1008921229322190992) (lf 62129856929895))) (node (node (node (lf 303109) (lf 17249050861) (lf 303109) (lf 303109)) (node (lf 56627600613411) (lf 105565196386356) (lf 56627600613411) (lf 56627600613411)) (lf 139100905971869) (lf 1826911)) (node (node (lf 3422724115) (lf 3309863) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 131955623329876) (lf 3288703013) (lf 3288703013)) (lf 13624713411) (lf 486444291670442020)) (node (node (lf 101715094462613) (lf 12214902838) (lf 101715094462613) (lf 101715094462613)) (lf 3557187619) (lf 1679437) (lf 130857723322538)) (node (node (lf 8191210140627843104918) (lf 11275477032) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297257) (lf 46734747664404) (lf 132507192058063))) (node (node (node (lf 79790579942186610048679940) (lf 1157563659344281824) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322021408760414342) (lf 117659958689846) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 4228341815) (lf 123710025195727)) (node (node (lf 46732801187861) (lf 3227961) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906349229) (lf 16644784218) (lf 15906349229) (lf 15906349229)) (lf 125908377247941) (lf 495453140528414758)) (node (node (lf 10404224882845128286226) (lf 15301910628) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638464533) (lf 15906480325) (lf 62129722662957)) (node (node (lf 106113677893785) (lf 14630920282) (lf 106113677893785) (lf 106113677893785)) (lf 9150449853405433495704) (lf 14967038103) (lf 132507192107241))) (node (node (node (lf 1679533) (lf 3178765) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 126456320278586) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 860289795624386718) (lf 15101321433)) (node (node (lf 7822230220957683957892) (lf 3211601) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 138553901154406) (lf 12819226795) (lf 12819226795)) (lf 963883583311200390) (lf 62129453998121)) (node (node (lf 2214830107) (lf 12080021511) (lf 2214830107) (lf 2214830107)) (lf 1499191) (lf 16040714443) (lf 139104127639757)) (node (node (lf 3615787041520735256611) (lf 98966247473176) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35738222026805) (lf 50033349713947) (lf 9445818464107210014896)))) (node (node (node (node (lf 1335429) (lf 16712016057) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 116559507521576) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472891) (lf 16980386005)) (node (node (lf 1187857) (lf 3162395) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 15301640264) (lf 102816082649251) (lf 102816082649251)) (lf 1597507) (lf 6913024035)) (node (node (lf 118209782145171) (lf 1105925) (lf 118209782145171) (lf 118209782145171)) (lf 132503030849705) (lf 12175328519692063703115) (lf 59930565173291)) (node (node (lf 6375596059) (lf 15435874311) (lf 6375596059) (lf 6375596059)) (lf 35737953443865) (lf 6107603027) (lf 62129856897071))) (node (node (node (lf 1351813) (lf 140754468831420) (lf 1351813) (lf 1351813)) (node (lf 30239724199971) (lf 119858847760436) (lf 30239724199971) (lf 30239724199971)) (lf 9298023808194401632412) (lf 53332690034719)) (node (node (lf 3422773267) (lf 3244331) (lf 3422773267) (lf 3422773267)) (node (lf 7315234853) (lf 123159664394326) (lf 7315234853) (lf 7315234853)) (lf 46734143692867) (lf 128108474179749)) (node (node (lf 6789122479188201341064) (lf 12885991488) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691405331) (lf 5436448837) (lf 1941613)) (node (node (lf 53330676293663) (lf 12215001142) (lf 53330676293663) (lf 53330676293663)) (lf 136902151184565) (lf 5704810516) (lf 1080995317913796814))) (node (node (node (lf 237585) (lf 3162371) (lf 237585) (lf 237585)) (node (lf 26940786663461) (lf 126456051843126) (lf 26940786663461) (lf 26940786663461)) (lf 4228309023) (lf 122610245099727)) (node (node (lf 86321931657363) (lf 3178821) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719399) (lf 128657893703776) (lf 3288719399) (lf 3288719399)) (lf 1026937276964839556) (lf 16040927463)) (node (node (lf 102814874558611) (lf 15704563818) (lf 102814874558611) (lf 102814874558611)) (lf 252230719546621972) (lf 5436465223) (lf 68726792429613)) (node (node (lf 8264866511433774596240) (lf 15302008932) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 279256166205636634) (lf 119311441764505) (lf 141303419363561))) (node (node (node (lf 647185) (lf 3293453) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 138550948364346) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 292768064666533936) (lf 123710025179345)) (node (node (lf 30238650343447) (lf 3277151) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 16644964464) (lf 16040583343) (lf 16040583343)) (lf 44535120453701) (lf 136904835916005)) (node (node (lf 4093911069) (lf 12482723847) (lf 4093911069) (lf 4093911069)) (lf 252231819058266134) (lf 1712209) (lf 132507057823917)) (node (node (lf 93469629776035) (lf 10201137176) (lf 93469629776035) (lf 93469629776035)) (lf 33539064504365) (lf 50033282596890) (lf 9445818463007429755056)))) (node (node (node (node (lf 1597575) (lf 141303956054201) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 125355600674856) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021037) (lf 16980287693)) (node (node (lf 663569) (lf 3178785) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 2031688) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644342851) (lf 1876069)) (node (node (lf 1253401) (lf 1187973) (lf 1253401) (lf 1253401)) (lf 132504104607917) (lf 129207314784459) (lf 495455339820105770)) (node (node (lf 12819112095) (lf 16107044871) (lf 12819112095) (lf 12819112095)) (lf 106115288719541) (lf 5839151171) (lf 61030076833839))) (node (node (node (lf 319495) (lf 141304224751809) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 128654940913716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356244535) (lf 6510338079)) (node (node (lf 84672462880915) (lf 3211569) (lf 84672462880915) (lf 84672462880915)) (node (lf 11611234469) (lf 131955757547606) (lf 11611234469) (lf 11611234469)) (lf 55530505183301) (lf 129757741613220)) (node (node (lf 7969822190145161576584) (lf 14228168788) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1482805) (lf 14027432139) (lf 62129722712109)) (node (node (lf 53330676293657) (lf 12886089792) (lf 53330676293657) (lf 53330676293657)) (lf 106115288604825) (lf 1761367) (lf 1974385))) (node (node (node (lf 9887797121271134814212) (lf 3227907) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 2066251531580122365960) (lf 138550679928886) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115691372719) (lf 1004422578034032798)) (node (node (lf 117108525670547) (lf 3162439) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 126459138850916) (lf 7449468967) (lf 7449468967)) (lf 47834058006599) (lf 57731273498697)) (node (node (lf 120407194820755) (lf 2031749) (lf 120407194820755) (lf 120407194820755)) (lf 103916265447573) (lf 7449862223) (lf 110016824881924623227781164)) (node (node (lf 2617548835) (lf 15704662122) (lf 2617548835) (lf 2617548835)) (lf 105016045559963) (lf 136904298930389) (lf 141303419347177))) (node (node (node (lf 647215) (lf 3244303) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 119859653066816) (lf 58827831877675) (lf 58827831877675)) (lf 292766964886405152) (lf 15101272273)) (node (node (lf 47832446984211) (lf 3211625) (lf 47832446984211) (lf 47832446984211)) (lf 35737416622121) (lf 468418346611163204) (lf 136904835915945)) (node (node (lf 12684861595) (lf 589831) (lf 12684861595) (lf 12684861595)) (lf 12416639143) (lf 53331750395977) (lf 139104127590573)) (node (node (lf 55528894275619) (lf 123155503644696) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860061) (lf 14698504347) (lf 6577340466)))) (node (node (node (node (lf 873787397950718084) (lf 1024108) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 16644374568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139101174472885) (lf 1135030266031145116)) (node (node (lf 1712273) (lf 3227941) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 123159530176596) (lf 1417261) (lf 1417261)) (lf 5570650179) (lf 59930430971941)) (node (node (lf 252215324504653832) (lf 11275378728) (lf 252215324504653832) (lf 252215324504653832)) (lf 8855301943827497320592) (lf 129207314768067) (lf 131407546245291)) (node (node (lf 14966579355) (lf 16912449543) (lf 14966579355) (lf 14966579355)) (lf 106115288719529) (lf 102157552558725185994768402) (lf 7449927727))) (node (node (node (lf 1368199) (lf 141303956250849) (lf 1368199) (lf 1368199)) (node (lf 100616656707747) (lf 102266795671606) (lf 100616656707747) (lf 100616656707747)) (lf 35738356211743) (lf 6376054863)) (node (node (lf 46732801122323) (lf 3162419) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685025453) (lf 125358956118106) (lf 12685025453) (lf 12685025453)) (lf 97926681079912863791333380) (lf 57731273482279)) (node (node (lf 50031738724379) (lf 14630821978) (lf 50031738724379) (lf 50031738724379)) (lf 33538661834773) (lf 14027432133) (lf 68726792478797)) (node (node (lf 123705863954589) (lf 14228267092) (lf 123705863954589) (lf 123705863954589)) (lf 7084382990303170461848) (lf 51682885648406) (lf 508967238281003056))) (node (node (node (lf 1286277) (lf 3350935) (lf 1286277) (lf 1286277)) (node (lf 3837174995301750308872) (lf 117660227125306) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 864796144299327662) (lf 6510329888)) (node (node (lf 117110136316053) (lf 3195211) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 138553766936676) (lf 11879702695) (lf 11879702695)) (lf 56630687948871) (lf 57731273269289)) (node (node (lf 981871590655615122) (lf 1105937) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366442524820) (lf 14966989007) (lf 132507057873069)) (node (node (lf 3422871587) (lf 2031761) (lf 3422871587) (lf 3422871587)) (lf 855787295844155546) (lf 1117015867454570708) (lf 141303419314385))) (node (node (node (lf 1695889) (lf 3195157) (lf 1695889) (lf 1695889)) (node (lf 10994520702001000833058) (lf 128655746220096) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744817) (lf 123709622460577)) (node (node (lf 87421443301523) (lf 3195245) (lf 87421443301523) (lf 87421443301523)) (lf 62125695672361) (lf 1663051) (lf 136905372803241)) (node (node (lf 1319069) (lf 14362001415) (lf 1319069) (lf 1319069)) (lf 31339772813353) (lf 101553901283135817486237712) (lf 9298240007368015970476)) (node (node (lf 55528894341157) (lf 131951596797976) (lf 55528894341157) (lf 55528894341157)) (lf 68723839311917) (lf 16980386011) (lf 1892567))))) (node (node (node (node (node (lf 548899) (lf 17249018073) (lf 548899) (lf 548899)) (node (lf 125905424130211) (lf 102265856147496) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187765) (lf 16980336845)) (node (node (lf 1695903) (lf 3211543) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 14362001480) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595480224) (lf 6778806307)) (node (node (lf 118209782161559) (lf 3252619) (lf 118209782161559) (lf 118209782161559)) (lf 106114751783085) (lf 58829979607107) (lf 1925227)) (node (node (lf 2214846491) (lf 15033491552) (lf 2214846491) (lf 2214846491)) (lf 35737953542185) (lf 1080978823360118928) (lf 7584211051))) (node (node (node (lf 565253) (lf 141304224653501) (lf 565253) (lf 565253)) (node (lf 30239724216359) (lf 12080185396) (lf 30239724216359) (lf 30239724216359)) (lf 7084401006900703232156) (lf 53332690034775)) (node (node (lf 5570207763) (lf 3326247) (lf 5570207763) (lf 5570207763)) (node (lf 4094042157) (lf 16644735060) (lf 4094042157) (lf 4094042157)) (lf 13624729795) (lf 486445941139210276)) (node (node (lf 88520954912905) (lf 12482723845) (lf 88520954912905) (lf 88520954912905)) (lf 3557187603) (lf 5436448843) (lf 1071986469458493610)) (node (node (lf 1318945) (lf 12080021521) (lf 1318945) (lf 1318945)) (lf 136901614297241) (lf 5704925204) (lf 132507192058031))) (node (node (node (lf 79791760533807327459983364) (lf 1157563659344150720) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707362447494) (lf 119858981978166) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 4228341807) (lf 123710025195679)) (node (node (lf 83417800140907063963435012) (lf 3326265) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8707709976289488486564) (lf 138553095848026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 954875284410613892) (lf 468430992672604198)) (node (node (lf 10404368998033204142098) (lf 15435874309) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538661720085) (lf 1941709) (lf 68727060930637)) (node (node (lf 123705863938201) (lf 15033171985) (lf 123705863938201) (lf 123705863938201)) (lf 1531963) (lf 999917878962077846) (lf 141303419363565))) (node (node (node (lf 918828892453732484) (lf 3195149) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 128655343566906) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1581121) (lf 15101321425)) (node (node (lf 1237015) (lf 3293521) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 131957099724906) (lf 16040452267) (lf 16040452267)) (lf 1035941177349128326) (lf 13282160193960348811304)) (node (node (lf 1946378261) (lf 12080701492) (lf 1946378261) (lf 1946378261)) (lf 31339772698647) (lf 16040714439) (lf 139104127639725)) (node (node (lf 11208532131) (lf 100065759117336) (lf 11208532131) (lf 11208532131)) (lf 35738222026797) (lf 51683154083914) (lf 8892402629997261095088)))) (node (node (node (node (lf 1597573) (lf 16711884985) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 117659019165736) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665325) (lf 15101239453)) (node (node (lf 139273) (lf 3195163) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 15435874376) (lf 129204361715875) (lf 129204361715875)) (lf 4765294659) (lf 7181459523)) (node (node (lf 7896026202252887867526) (lf 1089543) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 132504104607919) (lf 113813212455107) (lf 59930564976683)) (node (node (lf 6375858207) (lf 15436144742) (lf 6375858207) (lf 6375858207)) (lf 11511025036863824265240) (lf 5704933443) (lf 7584211023))) (node (node (node (lf 1613957) (lf 7449862207) (lf 1613957) (lf 1613957)) (node (lf 56628003266595) (lf 123157382692916) (lf 56628003266595) (lf 56628003266595)) (lf 9298010295745849426076) (lf 6510338135)) (node (node (lf 10134659219) (lf 3260715) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 125358687682646) (lf 7315365933) (lf 7315365933)) (lf 46734412128323) (lf 129757943210180)) (node (node (lf 7969714099905612644488) (lf 589829) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840803) (lf 7315529805) (lf 62129722712165)) (node (node (lf 35736342732825) (lf 12482723857) (lf 35736342732825) (lf 35736342732825)) (lf 101716973658265) (lf 14564368581) (lf 1080995317913796782))) (node (node (node (lf 368657) (lf 3187075) (lf 368657) (lf 368657)) (node (lf 57727112241189) (lf 128655075131446) (lf 57727112241189) (lf 57727112241189)) (lf 106115691405495) (lf 122610245099679)) (node (node (lf 99516071190675) (lf 3195205) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228259887) (lf 131956428636256) (lf 4228259887) (lf 4228259887)) (lf 1630279) (lf 1071984270166769830)) (node (node (lf 120407060603027) (lf 16107044869) (lf 120407060603027) (lf 120407060603027)) (lf 270245118056103956) (lf 6376005711) (lf 110016382146554406048989228)) (node (node (lf 8265006124671624773776) (lf 15435874321) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 270248416591036442) (lf 136904298930391) (lf 132507192074449))) (node (node (node (lf 253959) (lf 3326221) (lf 253959) (lf 253959)) (node (lf 8560118009301034107016) (lf 12885491776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 292768064666533920) (lf 123710025179297)) (node (node (lf 47830836387863) (lf 3318163) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 138554572243056) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 57729259987013) (lf 128108608659625)) (node (node (lf 4093878293) (lf 12483354682) (lf 4093878293) (lf 4093878293)) (lf 279253966913847318) (lf 53331750412361) (lf 139104396091597)) (node (node (lf 1351717) (lf 116558433779736) (lf 1351717) (lf 1351717)) (lf 33539064504349) (lf 423388398255423514) (lf 811091)))) (node (node (node (node (lf 1335443) (lf 136904835801273) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 126455112319016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100906021021) (lf 16980287645)) (node (node (lf 1187977) (lf 3211553) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 16912449608) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033746499) (lf 59930162520133)) (node (node (lf 18143619768341) (lf 10200743941) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607913) (lf 120410416439491) (lf 486447590205374506)) (node (node (lf 14966595743) (lf 16107233392) (lf 14966595743) (lf 14966595743)) (lf 101717107974313) (lf 5839151123) (lf 7449960527))) (node (node (node (lf 581639) (lf 141304224686305) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 131953475846196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356244511) (lf 6376087639)) (node (node (lf 1220629) (lf 3244337) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 16644751446) (lf 12684992683) (lf 12684992683)) (lf 55531042054213) (lf 1062977070777794724)) (node (node (lf 7969822190145161560200) (lf 14362001413) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538930286643) (lf 13758980293) (lf 68726792478821)) (node (node (lf 87045020344130017658339344) (lf 589841) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 136902151184553) (lf 52232641470487) (lf 62129722695761))) (node (node (node (lf 1286289) (lf 3260675) (lf 1286289) (lf 1286289)) (node (lf 3837174995301750325284) (lf 105565599039546) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691372703) (lf 1843297)) (node (node (lf 117110136283283) (lf 3211591) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 128658162139236) (lf 7449600047) (lf 7449600047)) (lf 56630151028807) (lf 57731273498665)) (node (node (lf 120409073901723) (lf 16912449541) (lf 120409073901723) (lf 120409073901723)) (lf 101716973625493) (lf 4058707078566841499718) (lf 132507057873125)) (node (node (lf 2885984291) (lf 16107044881) (lf 2885984291) (lf 2885984291)) (lf 105015911211163) (lf 123709622493337) (lf 132507057856721))) (node (node (node (lf 9961593105864873607174) (lf 3260687) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827026554915) (lf 123158187999296) (lf 58827026554915) (lf 58827026554915)) (lf 106115691421881) (lf 17248821465)) (node (node (lf 47832447049751) (lf 3228009) (lf 47832447049751) (lf 47832447049751)) (lf 62125695688745) (lf 468414498119122952) (lf 136905372803301)) (node (node (lf 1286299) (lf 1105992) (lf 1286299) (lf 1286299)) (lf 855785096552431766) (lf 62127843418185) (lf 9298240007368016167116)) (node (node (lf 29140078370853) (lf 125354526933016) (lf 29140078370853) (lf 29140078370853)) (lf 35738221977645) (lf 122060489179290) (lf 2040039)))) (node (node (node (node (lf 1089541) (lf 8389492796) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855876) (lf 138549740404776) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139101174472877) (lf 1135030266031079580)) (node (node (lf 1204243) (lf 3162407) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 125358553464916) (lf 3288703019) (lf 3288703019)) (lf 6644392003) (lf 486445941139456068)) (node (node (lf 252219172996694024) (lf 12080021509) (lf 252219172996694024) (lf 252219172996694024)) (lf 8855301943827497287824) (lf 981897982156300482) (lf 130307900137643)) (node (node (lf 12819095703) (lf 16912539772) (lf 12819095703) (lf 12819095703)) (lf 106115288719513) (lf 1744981) (lf 132507192090855))) (node (node (node (lf 1630343) (lf 141303956250817) (lf 1630343) (lf 1630343)) (node (lf 100617059377319) (lf 105565330604086) (lf 100617059377319) (lf 100617059377319)) (lf 4362592311) (lf 6376054815)) (node (node (lf 29139004497941) (lf 3227955) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 126458467762266) (lf 15906250925) (lf 15906250925)) (lf 117111747289283) (lf 57731273252903)) (node (node (lf 32437673615379) (lf 15033171973) (lf 32437673615379) (lf 32437673615379)) (lf 29140480991253) (lf 1712333) (lf 68726792478765)) (node (node (lf 106113677910169) (lf 14362001425) (lf 106113677910169) (lf 106113677910169)) (lf 9150449853405433594024) (lf 47834259308566) (lf 508967238280806448))) (node (node (node (lf 1417349) (lf 3178761) (lf 1417349) (lf 1417349)) (node (lf 97318121808009) (lf 119859250413626) (lf 97318121808009) (lf 97318121808009)) (lf 864796144299327646) (lf 53332622835744)) (node (node (lf 117110136348821) (lf 3244363) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 128658296356966) (lf 12819243183) (lf 12819243183)) (lf 98530627489893313900199942) (lf 62129454227529)) (node (node (lf 981886983952629915) (lf 10201653272) (lf 981886983952629915) (lf 981886983952629915)) (lf 101167217803412) (lf 16040730831) (lf 139104127639781)) (node (node (lf 6644097059) (lf 16912449553) (lf 6644097059) (lf 6644097059)) (lf 103366643761306) (lf 1008925627905638552) (lf 141303419314353))) (node (node (node (lf 1302663) (lf 3227925) (lf 1302663) (lf 1302663)) (node (lf 10994736874783114616866) (lf 131954281152576) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557105825) (lf 9445746397715736690848)) (node (node (lf 100615582834835) (lf 3244397) (lf 100615582834835) (lf 100615582834835)) (lf 62126769446957) (lf 43435877294147) (lf 1117024664621465828)) (node (node (lf 12684861589) (lf 14362402902) (lf 12684861589) (lf 12684861589)) (lf 31339772813337) (lf 132505178595533) (lf 9298226494919463764140)) (node (node (lf 88253503491431971867082756) (lf 16644243480) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723839311901) (lf 15101288605) (lf 1892535))))))
set_option maxRecDepth 524288 in
private def p2472537 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26c04c8c4d091532563f68c938e5a2072648c3f11041323e41f8c8d98da26d2645c099012e041c1d3813499131e14643c6890d8532161908348990704e42f44c8187c61cb44164c3b899e30ea63dc0b718f531fe06b836098fb0efc06e83c498f712ac2d94c7983f62d0263bc1fb0d4531d604e809b0fd620943f34c73813a026c41886f10fd531c6396869e98df319c4dc4c6d836a1972635c1ef01860d32634c22b0d89319e2bd865a8ccb1994632c7f913b9318e19087f498c307ec1a44c5f860211b262ec4b70d4d316e0fd86a698b31d643d94c47820e0e7c09a466580fa01e43298665188d315e25585a298ab162c61f4c5384562692628c58b17dd311e62389dc989302dc6164c47937a025c6238099189204d44d089c10b161894627c7fb188626b2626c3e31041312662389c1137a189404c80971892268409780b7137a30b44e04c4b83f60d32624cc4917e226a2624c58b0ff60ecc4d68c431341311e4de862501ce2704622c58b0b79310e07885bc98830c043de4c3f896e168a61ec58b0b4530ee3c186c298731a0c39786a0986f0e844d64c35896e16a2619c62f0cb530c62c685a6985f14842fb4b6189b22d82616c58b0b4d30ae3fd846498530ca41b54c278af61f0a612c433088a121c20689b098470e542454c21896a1a7a60fc595109d307621a836a983706d421c846e9833163c2c88b0c982f1a0c39c84b90d3d256e39b881e9223256c488808d017603045864c1586521fd2609c7fb135930461908c0f887e0da2428c90b10a130362bd8c0b8f0e1eea604c1b310e721cc03b4c0781e20db2602c57b0f75300e190836a98031c6438a852b0a1102fe05f834a97ff1b544dc4bfd81862dda5fdc79313a92fe63c986c497ef0f942374bf587ca0d22432c86500a92fce0fd8b4297e3162c589c0c30b4d213e4278b1297df13642dd4bed87f620825f5c0c306952fa625b869e97cf09d413d85e90bce04f40a185070a022c3246dc0c303f60e2c1a644cb9212236a215c4a50a6e132a214c42b00c210a25f2c83917c618545b34be3905a185c5c54be18d021a0c571879f15d12e662c18b9896cf10845b34bdf8a8214f43574bdd8c222dc4416861316cd2f6e29c851e97b3151c03386130efd2f5e2a184c697ab2b242e78aae97a72a2c2e78a86977f2efc5e98a0b0dc22a325e9c6e50dbe28525e8c099013a27044e485cf0cfd2f3e55786d315612efe5df8ad8979b2f045e5c77516392f265e386d11786026c04e89b90fda1b8c3b489cc978f1b44016802f12621b8c5e2c6b312892f0e5e0877116392f06416841f16392efe54986e314352ef65dd8a8f0dc6285a5ddc6d50dae282a5dcc193033e121a58ec60916392ede20e835c974b05f45c54ba3862e120a5d0c2e10fc52e7639686ae972708841b44b6f8582019a5a3c82d0c122c1a48bc95316de2d1c1bc8b9d0da21fec3fb8923128e245c48f837d1746246a48bc7f9126e2e9c5c98916973b0de45d389170ff22e7440c4b4796de254c5a387fb0fee248c4a3837b1256210441f8ba1127d2d1e4a98ba7122e247c3fc8807168e24da5cecbb7126d2dbe4a98ba5173a2dbc48f4b4787662d1a5cecb9d174e245c1d98b93976e2d1e5a38b92976f17645c94b479222007c06e8b4706ba0b041af4b658da21bc437b8b64976b069c09a4ba7974e254a5d9c21317631be43584baf89b21b0a5d6c2130df21d5c3584b6d87522db25d5c30b09012ea6203835a90f30ea418b848090bb01dc42e88789743253c5d0892e974f2e740788ba58ff6248a5d1c6fb16be250a5d0c027004215ec36c84fa973f128c2734b9d8ff224da5cdc76b00cd2e663b587ec97171dbc5c54b978f122e5634086c297272dec4994b918d021e2436986c4971f0ba40454b8d8c5619725c5c77100cd2e263c986ca911b24244464b878346118a447c90b111d2e1620683da97070c5c2444b8188260f6a5bfc4d916fb1a043634b7b804e008c5bb4b79898a019a5bbc58b0b512dd61f5882096e7193428d85f696e31dd40334b53804e008c5a94b6f804a008c190834c96db0c5c2454b6b876e2da618b826c96cf107c0334b6592862d7c4a34b638d122d863c986c296bf1a0401380250d452d7626b86c296b710e423648a3920e228a5acc02500460d325abc75f1059155626e85bb0aaa1b0a5aac6890fe92d4e2c685a88b4b16944994b51912622be48288ae969f0c8c1f88348969b1a2c5a5c5950fe92d26190837d06992d1e2d9835d03062d162a18066968712dc3514b418d021a8259fc41900cd2cf62c687f496770b2c13e4b39892214a428484bd166f236c48488cc966b1acc35885450eda019a599c6b30d6215142634b318d061cbc38a4b2f8d061c62596c53b0572019a595c78515952ca607b80f5164f08c41198b0196020022592c0b70b4d2c8e078836a964308ac1b44b1f8d6a1abc37d8216961700240fe8b0a963b181c0334b1b8e4a1cac162853b00cd2c6617481ec90e721cc433c05510a7214c4334b178f0a1b1258ac84f017a2c4e4268008962314743944b0f818a2c360048b0b80aa21344848864961324244264b078ece1d940334b05880e0f6a581c3fb103d2c0603b8851121621ca57fc87300ed2bf6252872295f7035c2d94af9840a0d7a57bc0dd0b652bd610986b295e72b6c57186d315d9) (q (ReplayFast.packedGroup 6 0x34145d48a9f03de1b4c3408d150d41354655287f9153218bc6338a849a9f1d644164ba5881a2e942454d4d838a122a6a5c5690aba1faa6a4c7e50abe1fb26a3c51b0f521c8a6a2c37f164533ee5428cfb15421fdc5534cfb99f61b444de89350db21b545528aa7153e0c5c1db883f0906102c20480670ef22f7c3f64d4384221ac26a0c171090934fe3b087230a6e1aba69ec19d07b52e965d2882c9a771d6c3ae80669a732c1c4164d3785160f62438c87100ed34d628887229a670ae414b4d318a861ad2643c4d9190d0b5e201882085ab0b5c16a83689a5f07a41ec486d80aa23bc4364d2b8c6e349e2c985ba9a471fbc34f4cfb99f62a9a681c731103d33ee67d8a43137a24d41db87f91a46349c6958aa5062e120c1f18407081610245148067062e15043c1832115320edc54287f7154213643648cef04420d9c6814d2d8cfa1fb22a0c7e50a821faa695c7f915320edc69187f715421e2467d8a431a4e206454284d91a562a742ed89ef01e233ba695c57b180a1cb468a8a9f0d5e12ac27a4d29832e1222693c7f915322a1437d86f50dfa2a7c5508aa51a4b13645cb4d238ff22a64542883f10822a946618a9c9a430c84078837f06d9347e0e484869a3b1a0454f4d1b90c22146428800890a70c0c02a88531169234648388d09a330b3c16683689a2f1fcc62148cf91ca242c4674d158e5a1d045548d13881a20b2688c0b102e60392687c0f113dd343611082669a170ad41ec4d0984621a343624d0785260f62682c2131751340e1a481ef04cd34060c88171039933fe0e18157034933f626c86c699f71fec5534cf989b22a12677ccef0d8533de1f1881e99eb1d0440f4cf38a3212a2678c593153533be3f785be97370f841ec817516351de63b68b9a8eef1ddc032877891ab242446a4ced8dc23102675c329088a0f32674c06300c21dea22fc6030cba189c516445d88be021422e4ce781e216fa672c7f10d852d6e5098acf14c20c045ad4ce389ca156c2b387e699c3185c30a806699bf1844309806699bb018c032842699b715ec3c286d919b31cc43dd4cd786be0d6c0bf80e299ab299c1f58a7c96672ccc01786b299a715042c24cd18d022fa2667c381065210d41b44cc5840e1ac25c7c03d171d325e015802f0b65325652d8a5914be323e2c68c3e991b1fb40c182bd084d31961918321147931664cd808a93c31a043418ade90e324244384911894a1482408c05713b901f6191834880b71b4c62c4059822e30b202bc05900ae180c4de8c650bfa27243fb89d10c5e31444dc405780b6276402c80570bf227244f08c6500fa17644d08911102e20443178c97191924464f0862f191e325203ec05b13b2016463287f700ae17e44e4807d0dee27444dc84d913c2027404d8099012e18bc64987ed107e26d435785b10b82197407381b5198901f64f089cd1222274434089b909b201f43614bff8e6e2072488cbff13a101f63c1809d013601f464987e680fb1e0c04e809b192620143f4407b8da61a7a02dc0571372319402c85f91986272202bc9e118ca1fdc4e88079013a026402b805b137a188c2c58ccf0cfe176c4d089b909b201ec4ec86d90f121b0c345868d0b46169c40e84b30e92244203dc58b187e273404e809b00f601f437b87ed0fd61d5c3d94ccf907a26e43fb89d113b231942c584d90db22e5c4e685a3103a12ac39688050d5d330e3178c66997718bc6364c6598ca270263bc7850e2531d636a86a298df06d42374c59896e13d2629c6810dae31da627c6890f2631a261bc7830e49304e1da848097a306d4331405980f2027404c805700b62f4402c861b0c42313c4ee405993ba330c30689c918de01644e68cbb13b22fec3fb89d10d02314c61b8c1298a7027404d807b00fa31d462c87ec986f1b4437e8c52984b026c04c8433184a30dc2444c738ff227025fdc09d01361e0c3f48c730eb22fec4e84c25813602646124ccd8642332e2c98cc98d021fd265dccbb1389331e3698b9698df330c30689c9138a18ac4188c6f13b1331609789a0998701e404e8bd10132015c02d861f0cfe278402c89cd13ba20f44ec8cc18e82207202ccc6500b126c6021825880b301e404e8bd10132015c02d80590c3e19fc4d889b5108227724d8c9c1138a18dc2c9805913c217a409c89b10ff627724d8c4671361016602c89dc997f164c5f74ca98c56319a627c8330cfd0166654805913aa313c4ec87f70ff227444e087870d1226e465ec6d9175d314e62986c4922b13642bd84f480b301ec02c891500fa016c3af87250e46147c00d84a5052a1abc58f8413100a20b2654c07b00fa32a44ee87f70f6132ee3158c6e9973147c3944ca993ba313e3b4809d013620c437b87ec97a301e465486570cee313c5e889dc996f09c41e54c4f93ba32a42ed89a1138a164c31b8c4e990332042364cb587c620b2659c6830d4132c637786ae995f1fc41b44cad86d62ca41b4487590ea01da655c6eb0d5d32a64e2805700b6186c4e489dd0b9626e44e085930c4e1fdc5f789d0994f164c2de4ca5888a30a2651c731103930be00c8159185d32860f786a09613164c621466580122c2444a407998ca199403e80790ca617e432a4c95813a026c64a4c9f8f12327611586c899371fc436249b180f601e44da846310420f8c1f583db1361326606e8136992f) (ReplayFast.packedGroup 6 0x12dc25c84b1027a050c2dd85511b2e1fd419788551b3e237c43486d70a161cec4b94d978d021a1c6cf4979864636246cb8a9f141a2a640fd8a9b0b2625e449987f50d021a1434386830bd2179c0a1885511be16ec6d0c5511b3e142c37184b50a561a9a6cbc3231b12365c4a1898915922abc55e85930fea168c61685e7092a02f429485bb1b4215446d5c4bd119a2354427868d09c136862dd8d9989da196a6cbcd971b1236846cc4da98a72150c2544da78fee2b2a6cec6870d0a1a0401b85a3185a12dc05e8d9c9b4b06dc6d1c85b113136862c683230fea2d4c2d18c2d0bce1a043428687096e02f42dd8d9f806e15446cec4e11b37002446c4d998b1a168c25b8a869b2f28445558d9706fa1fec5234d978b1607ec4e189811276365619187f5069a01f43428687018a02f41f6884f10ca364e25c85a29b23215446f4d8f9b122a9c4a98ad1143a266456d8ac514d628e42c683231b161fd42d386850d0e17a432e80a302ce030c4278141112a06da6c6c88f15fd362e1f2898a9b13362455d863715593626315862f1555361e19483689b0b0a4c5cd4d838af215cc4394d8181be106c1ae4d7f81e217026beca4f0e6e292a6bdc197039935e63bc8067098a1ad26bbc2e705d607b26bac2931a761c926b9cd3b0e45158e04485630e5625fc14a4d71834204426b7c1b50cbd2fe63448bf89adb10e42228a3e9ad727846b4c7370d3d359e341869e9ab33564573873715b135962b487b11ac702143294d61805a00ac1af4d5f810601fc3294d5d8f9a1f543914b2b8342044a04bcb2b1599012e04b804a9ab7356c502838313c5356e1c6838113cd3566398874115ad355e4f980f1148d35560c085b2932f01e430089969aa7026c15f82b30e49345625284bf17b9264e00b899299c716e41b64bdd8e4625fc3c0497b83d225ea5c2c9e5074e28824cfc1fb169d266e52583a713ed265e2f8860512fe019a4c9c0d7131f0d7c1ae82c10431262e191838718c1261e21a838108d9260e28e84a892ff1c8c15c872a92f70ad410b4977865210d41c08b2092e707e45a0496f864234524b5c83b17b900764a8801c92cf24e44b54963926a259a4afc92d12c52576492895e92b325644ae490d92822432485c955121524264a68908920f24c448349059242241247ec91911f923de4a488f691e7251447948f1923a23c2477c92911dd23ae49e88ea91cf113c5c248cb9226239a01cc0290071022e00f88ca809700a4025404980520122010c08f004101160478044804300c401040458062011200ac0150115004e009808a80230044045401d932e00724b5c97f0039259e4bd801c92c725cc00e495f92d600724aec99f003924364c3801c9217266c00e490993260072483c977003924164b3801c91fb257c00e48f7931e0072479c98b003923c64b1801c91df25bc00e48eb93060072473c95d00390206040801c80ff01fc00e403f807e007201ec03d003900e601c801c9197243400e40838106007201dc03b0039015646580548013232c00448c79196231a453c8cb114d218e46588629107232c441485991de216246ec8ef11cd01de482807690b7241442d4857920a215a45cc905117121ae483886a90ab241c42a48c5920e23da460c90711892276483889c9113241c444487f920e21fa45fc90b11f922f648588dc9157242c455487d921621f2437c90910dd22a648488a8913f242444f488592122212349c8f30d2521de47886928b3b23ac2ce433391820cca437c8bd066521ae45f833280ef21dc03b405590de0152434c86900a9216e43580548013216c004485990b2002242bc8570011215642a800899a31b546684bc990722f22594c03316512c9e01a8b2698f300fc6714bc390722f0a426c02510992e263448b8896731b5c63c40fb806603ea182c093060906de04881b6837302440dc40c980460322065c02301950c0e049830283ff00940ff4201804a080207cc03301f108de01a8236846b00d411a4239806a08e226fc03709bd138601b84e0897b009c25e44bb804e2ce2023c027097500860108046808b0084022457d812a15f2063c023018d354641a8d129a0b0eb45d44cd387523412645c09d19a52f5e2e98c8a973f00fc5cf4589805e2f5a272c03f09c913a601f84e889d700fc27544e7807e139a025c0390095161e04e85888b0b02742c2431b813a161a070c02b01c1038e01580e281cb00ac072409b81360c6a18cc09b06310c7e04d831e83a302640e840498072012259dc29f1675073604c81cc822300ec088410f8076043a123c03d048d090601e8240822700ec08944c7805e131a18ec09b0639087e016821e839f02640e74245807a0912124c03d0491090e01e8242899300bc26444cd805e133210ec02d043908660168218843700b410d4217805a085a680c0991a0134460158d10922314dc488442b805e10aa426c6810d161a340048201109a242444d4d158fe20cac0ff86a099f706d41c4846e969b2d345534ba590722e925cbc51b0e512d3667d897b137a1144229808b126a0edc5a68317107e1bf46a4872d174a20745544b4d9aa22a7442087f7154233ec55287f915320edc2278a4312f626f422884530116152421989bb126625e468a8a2906422d34656837f13de176c54288190db2136437d8b97153d34563fb8aa1076e))) (q (ReplayFast.packedGroup 6 0x18ac5624e178d1e38562cc87f48f2b0c8c34487f50b36166470a86c50f2a21d442a827b03e2079270ac229044a2c02709c56d0fd1383e6ee8ad11bba045c5788a391c1e28745628e15150210e41f28e13070e11b4129807c9c2b276c4cc8953064637245aa8a950b32166c344879306461b745fc86c30452089426b88551b76213c43a8449079a0fbc1f68e1110c9384e1f2843912aa277450e8bdb070e2ba4236807d049a2fe2708c5750cb5383e3fe8ae29c1b1acc35782c3042d382e5ef85849c1337245404e0787da37b60fb834891ab23544664ddd8ff2045a5edcbdb19c136ee2cd859902822c026d8cae70af62a425edc775105a0b0415b86b50e4a1ca4261856517b525e63fa85e70bd22d5434585270a9604f428584cb10c9117e37686f71bba15ec57041179b12117c34a8979022e2aa45698a3b133a255c55c83231b5f162c6d887f4822f045c55b81171472362408b8ac515a20c8c34a85930fea16ec01b8aa712a636ba6d3c75f0e4620b429c8dfc822f362408b8a99141e24dc4df897d155628ac556858d0646369c7038ab30fea169c2d1868f0d222f9c2f385e90cba031406180bd0956215c42785010e160504359889910ca07bc0db83ed05f60ac26d3c6f7197f2ad4441cc67150d045e34a8d891bda381c65f8a35145228bc516858b0b4e168c2dd85bd0bce17a432d865d0142123c280813d09da045c25e80c71106234a65fc3231c0e36ec2c98cbf1b4d37ee6b68d869b770c8c54d8ac10b1636ea65fc3231c0e36242c98dfb16aa32fc5484e078ebe20b435785431bfb060c30d4dfb9b12164c34a85bb0b7a245c3fb8037064637f45504ded9bf628a46f68e058b1616ea6fdc6ed1bf6380e54d8a891c03314455f4dfb8dda164c6fd8acb1bff2fbc5454dfb8b260c8c34a8dfb0b7616f448b8593006e13645428dfd9b5e1fd26fdc6ed0dee26e66ee8c6715c125e622f8979137228ec6fcca1f1bef1fec52a8df31b7d37d61f28cfb140137ce222837d1be308ac6c34def95ca37ae5f78a96937326e45018a2d1456164c6f58a2508721fdc3fd8a33144208ac194838106d137b63768a3309b2289a6f5c9a9124236dc51a87fb14420ca45aa8de98fee28ca6f3ca331bc32fbc51349b9878e0c8c4dc8a1315762ab42c98de114ee0f941c3807d1bcb2d6c0f787691bc71bdc3584de1939225046db8da7959a2d546d34ddf86020e1c2364ddd8dda2a3a4e8c3b9103126e66c489b913a2283a6edc7fb148927464e883230ff629142228dd986fa2c824e8c7f7156126e6191859f137228444e88a751ba710e41c383e506960f3467d846f02ca028c0c38147019221fc44849d1938a24f46db8ac11b761fbc4e88a110f26374c36186dd1511374e26c8a889b772d544e8c7f7157d26e6191859f0b2626e448d896113a2282421c83e50fea16ec2de83cb079a33ec24d81e3028204f40a1884f10ae21ec44580c901f20dec1a549d1923a26946db8a1916aa36824dcc5930646167c4dc8439070e0f943fa807d069616ec2de83cd19f600940f880a1006e126c09e8dba937326e43fb89d09b9f310c52849d19b9e1a244a489d114f6374c5f28ae09ba71a242c987870b762a3c3448947131a1a4434785930dca15ec26a87bb1ba61c2c0a185ee9373164c2dd89b909b21fdc6eb49b994de2a4449889b91b6d375e4a489d114f636dc56f497995e225e451c4dd38012236463384e092f32adc50e8d891ba62b4456283230b3e254c4cc897908720e1c1f28cfb06960f341e5807d08da04f40a181d703ee0bd4064887b1152213c347827e92f31fbc5408dc90d121a3c3488ae31502276c4cc89dd12aa254c19185bd12f21ffc5f28a5315da0df407b80f506d2215411388750ae6196a6eacbe515d925e622287ff14a5117e1e3897908be2b7450a8a31155e2af4191859315b61fd46ea8a7908720e1c1f2807d08da09341b487fb149537564a289cd1b6e2b5c34487f715a9372e17b87c088bf0f1c4bc845f15e22adc51c8dcb1ba7373c5624dd18892111c4394dcf864637362c987f49b9728746c58a810d0637264aa89dd1b6e2ba222fc59f1b12117c49c8ab9141e24dc4e0897d155628ac5568d8b03f60c8c5398db715661a0c3fa859b0b321fec522844506fa0da41b5807d069a088c1f7884f10f6032408b865c88bf167c22f893b130224f450889c5145a2b1c6c581fb064629d46db8ac10d061fd42ca85970ff6291c222837d06d20dac03e834d044603c41f78dbb8192215c440445f8b26117c6dd4d918ff6117222fc5931b2228ec22f87f5065237126e3c4451b8b1fec510445f934e25944d4891f1242164c34286870d0628d46db8a2508be33842f3865b0bd206cc14e85271b87050c5864d918b260c8c6c887f50d0236863fb8a169b230c8c2c981fb0fea1a0c34386850d02164c2dd85bd0bd2179c01b8917028636446d04dc190fe21a26dfc7f715c936f604a80910cc136ee56989411392284c5178d8b064629dc6db8acd1b731a0c3fa4db78c2e18546dacb0716ce20b26d9c9c5002a004400988ea9b6316ec6d7cd8f0cb536ae25e800911a5363e24d854d0b4e168c05e84ed0a5a36aa64ac3230fe925e66c78979192a298a6d6c8551121367e0c480a902ca05124bccd8912f228a45018a31123e25944d38a2d145616342d185e90bce) (q (ReplayFast.packedGroup 6 0x18246d089b51156223a4dac07d07c620b439683e500ae368430483231c0e39245ac8bc90d421a0c4da890f1226397a4dac72d17862c1c573899113a637e202fc69b03ee07ec012806f0c5e18cc31a8e4900be093c455860900ae223a455c72d121e244c4a2876912a22f1c6fc488f979a2f0c5df8e4e849f20b420f80571cca2c7202fce4903ee07c401283230bc6017c2238439136a26cc4b8887515fe368441683e3069602f445589a310a9017e72481fb0bc6017c12789b51b41093e1f2846f08da02441808d8d13121da44ca405f9c9207dc0f881fb0646178c1e3882d07c6015c304834b079a0f2c21380bd0186051c02f88911126223c44488af01f60dac1278c258ff628fa127c1ef08de11b4048830105ea09341298aff04fe2fe44c4898d132a1bb459a406f8d360c8c5ac8e07049e01a403784491caa309403e83e3105a015c3968da11cbe36bc7318bcd1ccb1fe449c4e638ff22aba72fcbc90d421fbc6ca4c25889239646128e5783f6015c72f8e571799397e4a28bc315b2319c5464c2588920c8c41683e300ae0f346128e5e9cb339544da8da11caa0c8c41687fb07c628fc1e68c2583160daa127c5e30d362d1c724832316b2093c2228bc5184a398c03e834d07c620b43048e5917923982731c1fb1cc31fec72d4e5f905a107c58e87fb12492f163fd8d6c849f178c34d8b471c920c8c12783e306960f3405e80c3028e223444a81b70cb9093e2f1869b168e39241918b59105a015c3048da1049e0d3472c86d11792397c016802f1789397e5c58bcd177d2f2634a8bc9177d3966061872d1cb21a9c25c8e5d9b7a369432e424f9c920c8c5ac81fb1cb2093c3fd8d871cb7292c4928bcc9cb3393c4a28e578ed2254463389309c9f1cb45c58bcd1312272c56c8df98f7a1eec17b8d829b431cb4304892d163a2c1c5c5877514fa29fc53c868303f61b843504b479c920c8c5ac843907ca11b403e834b079a0f2c17a82fb049a07c405e81471b0e224444988af04fe268c42a87fb12d1268e2c7891b8d1e1fd234dc69b118318bc45cc7f9141d1aee14487248d371a6c35d8a091c9613fe1f2843912c2246c4d185e300fa395445c84fe8d7724744d28bc314361e1c727469b923a26946fc891d134a2d1c7258a09179a2f0c50a8a1b0d361b4c6d0469b934a247435d8449168e392c5048bc314362f3450a80711236268c1918e3b1cae0f341e5813b03161a6c4328869069e30e445488c1018609fc1c881db06e1395e48e89a507c60d044168c390c122c1c50c4b478d76112448e89a51caa28245e68bc3177e269448e8bc314362f3450a8e4906461a6c03e8c3907c62d1c50c4e5587ca06b423746bb923a269435d8df9853a2c7245cc3ed123a269419181fd054228541e58bcd0872282235dc3231bf21fdc3fc8a17141e162c3fa86bb0b7513fe724832308720f946c6846d079a0f2c03e834b00ea028c0eb81471122224c44e88551172216c10084b1060a13fc3a185790a6537e648e89a51bf239345048bc31ca7286c6338a0a9ca3162c3fa4e4d836619726fcc91d134a178c6fc8e4d14122f345e18a15143630e4727cda71431393648d89a3064610e41f283cd069e028c0a3889310b638445054df99bf20c8c34d8a091c970dec3fd8a049bf324744d28e491bf201f41f183e5105a28243048b0717162f3450c8a1b18722852724c32307de391e062834a9bf3258448d89a30646178c34d8a0908720f946c6834b079a0f2c03a80bd03ae051c4488893113a22bc42d8201182e09fa34dc961123a246c4d289a3179a2f0c50a8a1b03ea38ec43288691c5e1fd4342869b10aa02f42d54d8d864610e41f283cd07960d2c23680a3028e0b2c6c649bd822e37e44de8af09c8b0054008803c9c871c5429587189157223c455827f079e028c0a34e418eae38f271fc7630d6938f637586b09c771d0c2bc87ba9bf3045c4de8df89c1f1fe455c4dd38ff629524dec603137a28326dac43907ca0c8c1a583cd08da33ec23780a302ca0bd4064887f10e926f649a89bd0646178c6da8a9f179a374c5384db5926a26f40fd8d8b14e22f0c55286e118722a8c6d3c6070c1236d208bc1171b4e383a6eec4b7144d369e6d38ddd15a138e63468b009c6f29dc4bb8a489c6b09e41e84e2783f636526eac58d1625369e6ea81171b4e389a703c3231c0d38ce1a68e258fde16843514da79c4a0c8c1e387f9154e254c4cc89db158a163431587f5162617a42f3813d0286050427e8e3115b60bcc5748da70ebe20b43948183056e0b9c30d82950a8607a435a42f3893e2f9c34885010a0a1c2c428884f10ca2bfc1f681f705e60ac2718c49f1b161a0c34388510012225c47081b70cbe149c2a5850a9c5f163c2c8884e9c5b1b8c5a14e2b9c3e37cc51f46658cca06da70fca790dda29ea6eac1171baa383e3fc8a389c13385c3fa8dd78b3621526eace0f022e37546eb8e2a8ea31d4402a89029baf387c7048e251b161ff46eb4e099be638244008a549c13362c3fc8e089c57389c08b4e2984fe22bc4404dd5822e3754713c7f91439375670781171baa38963fc8af09c471cbc6064dd59baa1fe456d86e3152938864e7898d10e5375670f81fb1872362c3fc895513ba37545404e1f8ff22b6a70ec1fb18f71a8c63d834c9c3702dc2d94e0f9bba2b447078ddd1c33) (ReplayFast.packedGroup 6 0x17a427e814302820bcc7188ae915b61d7c394897b0d4d094e02f8075143a2bc455382530c5e2adc4ed899912a6045c332c80114a5045e31986351c92381c191844506d2088c11388af022d094e50e8aa70bc63a6c34d407580ea18ac5788603158901d6191805f1d2e28745788ac51d3a3a845718df314a601d41c38a8110722bb433286db0f120bf43e0857b152901d66f98a5313b62664578859f0646381c3328839150210e41f28e551b6a0f341e5846d00fa0d2c03a813d028607c4129824d01922fe4714466593b626644a9884b08ce19942c98c348ccb1fd474985e912f21a3434581430282199432f4ea1943a017c74c883915020f941c38d8b00fa2b6c0f78e9f8dd61da43584da395d21a0c56d41b78cba196c0c481b70af2368a74ec05f1b422a0474dc8391d332bb46338a949d2f180c5784e958aee1ccc3dd4e93827a17a227bc04309ed22660db807711313a4627e87229d1f05cc05880e09d030f941e64e7d8ebe1ad2709c32307de02fa02fce1300be28bc5018e811cf93a361f9881f1d170a8c1e54e899cf633aa6e5c7911b953a1e224844715fd3a0e2b784d509f13a06410881d16ea0f8c1f983f5144a397c74087f9145619740d38e830ff62884742c329070a2c8a741c433088a12141d08a209d03269c48f87fb0ff2288451587f706521114519822b06e203dc32e865b036e14bc6d149738e9a25ca73fc43918dd39f67098a3898df0fac63749a99352004400a8013120939ee0c580a9028d39e634086d70d4539de00988f09ceb004c4854e738c5e09446ca8a5280df224c0374dc19b820322738c7f9153139be05085970b7939b63c98ae29cd7172c2ec89f08a6b14d42c24e6983e22c32733c597015216f272cc893028d395e44688649c9f03141a74e27864639241a580bd028d384e648805e9bd31fec5244de58c7a16f26eec4d51919371e3a482fd0f79323631e85ba99031d343a58b0c84a31fe46ed411790e2389c57f405f822e017c51d82510c0628a2128ca3b145e280c51c8dc7191a28c46408ddd04a2393c5124251935224845e08bc31b4e1cb451b8a350f0e379412887bc9bbb1b5c6f44c819cb2162c72b8e5f1bba28944d38965123e32043c18e6703e607e47098a3706021e44236847307d206b46c1865a9c2726a44908e69105a2c7432d82bd1c2539a64d389651352247c490872d0eb22e2c51a81630d06305c34f87f510ca12c47344c818b1616ec51289a712ca247c6408a371cce07cc0fc8e6b105a0f8c237846d0cb630f40d681b305ea153425c88729cd7269c4b289a9123e24843968759171628d40b18683182e1c4c432869f0fea1244734c331109d32061808c8119d9399e6398a269bbb26a44908bc11b4e1cb451a86831bba1a7a730ca370f1228ca72fc62f1cb31fe45154e578dc6289a646c9a912420f1c5e68a25191a393e1c08dc4991b26a44908bcd179633741f18a2508da0bc41808a370ed21bdc6468e2b9a9216125e5cbcb1059389e43284af10a1387e343868510a137964d48921179a28c45e08da70e5a32cc51a49bd8c5e311202fc11700be2b4c50983c7137a29dc1f2838715a2362c03e8de5159126f64e48941179a2b240fd8bc31782369c567872d159a1b84659405f80be26f26d0c4390b4131662c7859110a12f2631789cd8b16310a4deca1f1bee2bc202fc9bd00be045a2d0c3e519f501be0a383cc80bf017c50e806f06f2017c1be838707162a045298d95186a27344a983230b1616f43fa85bb179216840398d9c9793162c03a8d9c8b4327343fa86850d02276c4cc89dd14a616845e4845508ae152462c4d958c5e30d64008ab69793217443a88d9111203e405e8c3509c116864ee895517922f02037c05f00de168450e4bfb811e024c12e45a197f61682639c4b70dc6168c3f78b428b4327344ed899913ba25544a983231c4e16841a64bfb83f62732046c913011a2f344e54bd7892a1fd24e6c95513ba2f3456d45a18fde1684352872d178101be02f85e30d3601ba457c591017a169a257c58f095e168a353c5a309561ad234dca811c0e39241918b5908720f9472a846d079a0f2c03e834b05ea075c05e8147133213fe448889310aa22bc4d1827e80df13fc504405f8d36017c1be838700de3092127c24f178101be191869b07160df403786a70c5e273473081fb049d2f264158b1d057e120a4e6c9ad13422f5c4e046a786fa01bc02b8e571cc2093e396860917921a9c35084b70d0624c45838a9080df20b420f8057163a002c00f800d001e243c3fc893112ce18bc62a8dae80bf1a6c02f806f17f62734317824f18e639943048bc3160e27543c38b518ff22aca4e6cb51139a015c34d8b510e5a18241918b5917921a843f786831b7a36544878b0713212fee02f80570d3601bc5a8807d07ca36825a8c82d07c601f25a3c14716a209fa4eac7f9156926d653c8e1f0dee1e2453f406f83f6009419189b500de112472c49b5939a093c31789b4939b38ac5a389cd17f61d7c4ec878713a938ae4a2875f0ed225343c38950968f18245e68bc3160e2b643c38ad6936b093c447c58b0b7600dc6d7406f8bc607ec5a38a7900de1d7c3b48a7d0f0e29fa037c1fb14f207bc3fd8e2b0d61017e34d806f0c6a017c44748ab87720e844f3488f86462d647248e0700fa0f8c1f2882d00ae)))) (q (q (ReplayFast.packedGroup 6 0x1fdc5fd4c3983f630e226ac7fb0fee311a02bc84109aa015c04e44d5926225140fd8913121e007c3fd8ebb124a3adc5a1837d1d7107de2fe8dc90fee13540fb47958b1a2d520fbc3230ff6311c3c381f71b9637cc36d8b550d122fe411289691482248c4d58a4716ba38241148e950f2a21a46dd844907de0f326e5c7f9156113563fb8dc90ff60c8c62387871b9611141be8df306d6361c5ac8a8f139e263455f80f501ee13526e5ca41149a1b9464344d5844e088c70b84d51601372642080570131311e56f8df3149d2fee56a89dd9be6292a4eccaef11db2754420895113b2027457383231d3223b46dc8ad891db210474c895113b23ad45738b550fee2b822f7c5ef14390276309809c8bdf3ab44768aed15e2012c02f85ef152a2fec55b8c470c1a2a9c4ee8adb152a1b945fd8ab70c4a17f4562863b0c7207ec4ed899912a60c8c1a68dc901862bfc4ff8dcb039617442b6867e9b93381c7248eb710cd277655b8c470dca276c4cc89dd12aa254c1918eb5179a2ba456287870c7218ec2c689a30fea07dc72486911d2a3744433886910aa2bfc0a18e348c83381c3204bfb8c6e17f45624031806200d44c481fb04b1024e04a80930f811906724864096e31dcc5b849c597f607ec4e5494d8bfa2712388c099158225345e645ef80be2a5437285ef15b607ec61c805f00961c4455b8c47152a17bc56d81fb0dca276c4cc89531b922a9c75b8eb91685311e1c5837d13fe311c52945ef8dca27744aa8eb515d207dc4ee89551d6a2ba43c38e95179a2b141918e1713b626644a98ebf0c1a2a9c2c687f50d2217ba75fc9dd12aa2f345628eb515d214143068aa70b1a179a75ec6910fe91c4602f8a950dca1c4456d81fb1872017c54a871115b607ec37289db1332254c1918dc9154e162c25b87f51d6e316c2d48e4f0d0a1a1c3a28b148e231b944ed899913ba25544a983231d6a2f345748ac50f0e164c3fa8e1703ee1a4474a84d50bdf1c446e88865109e050c2f783d08e230c8c1f7813d079e17be38885ee89ab15c426a85050aad026675a875f005a00bc35a407980f2026275dc60d12693ae634286871d71311e0e585d1188d027669c841f19bd026604c809d0cfd270649c89c1179a2aaa1f6c037006616fa046c08d13850ac602a88e883ef0fb40fb82fd04ea1cd41584e4f86460fbc7274eb98646381c724834d162b2c544324eb789721d0c62d4eb596ae10844b54eb38d063ac6397869e9d33162c2c98aa50c062b0a476c05f1d323ab2320c07715fe23b4320858d10ce3abe25985a29d5b317c5768a8112cb10e44b24e9990762bc262fc387150125961f28c5e88d31f041f182f10901017e02f807508d23a644b2883f1d572dd45124ea989b21b0c3f785ba9d3b0e3473f496588d201d44d38965123e28bc5018a371d3a18d43198a270dca15ec6e58ea790e23a9672f8ea110ca3a8e3a3881c9d430fd44104e9d80ea28dc5178c67144d397e1f98c278e92207a02cc059188913fe39f881e88d301d4517805f14763a6441a8831146e397c5018a25060210e44d38965145e3a6c4f28e9d06f20e045108a270dca15ec0258c270f821cb43c187910f0e1e3c51a872504e2197c0d381ad08d213fc43a83cb145622243f9833101f216f274ec43914060c044d38965123e11b423983e907ce06b451386e50af6309c3e0872d0f061e443c387890f1e28d45198aff0e4a219c4bd874314621bb43584e9b871a06d42394e9980ea28e2112c68d044a1b1274bc4a50a6e1322729c4d909e9389e6988e269c5315e429887ba9c4f1ad435887cd1c332bf42634e0f8b1a168a5adc68f10a9045e2688d8280eb045c02f807516b632445694dbf8e8e1eea5adca13078e20d44188a7707ca0e1c5ad4db5898e1ad26c6c38b17d52d763cd8b5c9b0716542dd4bc5812a360a4bcc7fb14a123063fb81f18ff6293208bcc9100ea017c08b8a1f118220c4729411780ea017c4bc81f1133a277c554811715060e1c5e2862b0c6a18cc7248d8c978b255c4ce83231b1636bc7074117907e2bbc4ab89df133a2f143fd8a5506fa045a0f8c835106207c46da8e3114ea18ac6ca4db586462a945618995129e275c53f862b0b1a10e41f28d8b15b20f2c5f385e704e22b9c27e875f0e5107c62f181f11c62365431787f914e5235e46b84de89ff041c2e9813483e30c8c5528995129e29fc21c83e5070e3954236834b00fa0f341e58e0705ea028c0f884ff1c4d25e6191859f12f236d44ce8957158e3864541843907ca0e1c03e834b1c0e0f2c1e68da108da07c409e814305ea36fa70cc9791b6a2b1c03a805f107e2bbc3158bc49b6b167c03a805f106a20c46da8e191c5238c621c8ddf87ca377a714c835186b1fec51f8df3186938661918ac3132a253c53f843907ca0e1c237846d069601f41e683cb1c0e06cc17a80a303e236fe064887b1152213c70b827e9b6b017c03a8831106a368453a862b14fe36566338a6e92f301d419189790c061fec52a837d06d208ac6df4c358fee29ea4bcc05f00ea10e422289791506295441f8aef178a18bc4008ab8978b319c54b4979906a2f1234dc7570d5d01d66488ad100be2874578807506fa0e1c5298a811072365474c42f38d6a094e4bd872880eb01d455389db1332254c5788a1d064639241298e19158a16346ea87f50bce) (q (ReplayFast.packedGroup 6 0x244c487801f023a3bd41b6893d1d0616f426880a704462c0237ac00f001a002c1db8f0f1d31174e006800b001e00b449489551a0a241449286f5128a174c47e802f001e0034005802d0ff21fdc359893911ee1bec4788639845634822e9c6f5001a002c007802d125225546828905124a0c84487801f0c72250448e85d3127225263178dae923b3bf44aa46f5801a002c007802d125225546828905124a1bd448c83b9126212dc4a4891d1e1e00743a086df0d3e1fbc61f46398bb618e24a4c4b70642244c487801f06fa07ec3718b431896316c3438685018a02f464046f5924a0034005800f005a24a44aa8d05120a0c841bf80c312a22524763800f001a002c1db86f51daa39a24a8ccc112a23b6448e83b71e1f1bf476a4ed98d02003c006800b03f61b5c76c4f0d8f2e21c2785c8cd10be008406180469e1320e44164f058e962072780c0a30289309e2008c269deb1134076836a974720e45d1492992523bce007800d0016242a494c00b001a003c7798959124a3bd44828f0512520dfc78089671baa258c2e58c96925324947828929065224647328efd0b263c22782c925001600340078ef312b23bd44828929065223ac30189351e0a0dfc48c8e651e163bf2782c00b001a003c7798959124a23ac301893512520ca47828e651e17162c784c02f001e0034005802d0fee202c35988f719922512783c62f001e003400587f718a223da782c00d0016003c4928efd11fa3c04781c7f912cd3c064948eff888a0ca45914efd805600a400583b90ff204dc09981bf02253bbe0618eee9b930034005800f1dfa24246e489450d023bea77ec6891df71fdc4a44639877200ac01486389df3176c31c4ef39252003c006800b1de632444824ef3801e00340058ef3121511de1af847706c13bde2488508919303dc2de440590b62324202496581862592779c02b005a3bca77ac02b005a10741b04ef3875a0d7a778c40707b13956170809a886f10dc72a4eef801e003400585fd186223aa776cd190f813bae239816d08d93ba62968c3c9dcf3b94237816b18593b960b78c2c9dc707d462c42d585f20b543de4ee18c4e319a76fc23f08aa0dda76ec2910e493b6e34b881c9db32d0c48346978fea1a5c2d14ed5805200b476a4ed781ce069c0964ed5862e09ba769c3851be13b46717889b03fd33d61f58cf49d370c0474d4ecf8d0a1a1c4274ecd810e139a765c7890f793b261fd8c609d8f312c4784ec58602261a761c5d5192d3b0626c8c889d7f18dc6284eb989b218dc2dd4eb5826e04cc0c981ce9d5b1d643914e9998ce0072734ccc10039398e25c84b11619396e27e85e69c97065c0e74cb383fa32ca71ac7630ec2019a718c3b31c2703741ae4e0980c601843bf4e0789b237de36e86c69be713646734c4789b613745804c39884610940334b45905a108c2128b4496df20b4358818316dd2fee1ed83e1056e10c25e9c3db056e0f825bcc2d103b609f25adc3db07be0b946994b3f84261ac258bc6a116171fc41a449d98a52011a4e4c2130ec61d841ad835f02fe019a486c9c90026004448649c583ea2c2a4e0c401134b1d3440f499f8d0e0c943fa494d806e219c4a6496587e20d2a4b0c3ab175125362a9818f831e2bfa49ec36b05a60db2268c59509a216fa476c5b303062de245ccd81167d22563448b168c830e2c4cf463d8026005401d4639839604da2f7c4c51955135631b8aae85430c5424342518b1a17a2127c3150fd107660ec820080633244018408d8ffe1c12018c05f0bde00c40468a1e83ef0e245f5408d811a282472588b91436023450483e508720c8c1e683cb12c2195c1a5807d08de11b40b380a303ae0a840c382f90c1a28342c580c30fea06e442687fb112a281444f8237181d023619188b9106624744d2809d14321fdc50b8b550b16164c50686031421015e2c58a0c806317bc02f80570062276404685fd03ee093c1be8250849f25943fb8a7b0ff635b46f88a3e83ef18dc7188a74811b17f4561863713a900c60188df680f3128c26440318646195c47680790bb617542e7808d177e00c45ea89f111b62a62018c08d00f217542ed88410c6e2534018838b13ee24644f789f303f6093a018c93d06462d6461c8031138a27dc54f84d51519023603c85cf0baa176c42083230cae18f41c581f706ca11145ac808d17a62a644df897d138218e431d8641044e361a046c637129a023231ec9a113e2246431b8bcd13e507de03c85cf1bb61a544208637129a1fec0fb407990821fec5ad8bfb06fa21043fd8b5b0c7a01e47318c358dc230e203cc84100f22d44732809c97f701e44928a4b013a1b8461c8a4e8c7b01e4191863f0c7a18dc5fd844516b20dac6c380330b6e03d411382230fea24f4341868f13962c0249ec93d0bfa2b0249ec09d0bfa24f25fdc5fd148d2d6e42087fb00f21a545ad837d04a218dc0fb4b5b90821fdc30987fb00f20c8c5ac808d04a211146c3822b129225aa046c6950c7e18f431b808d0e2207dc222836b1b0e00cc2db80f5044e088c43a8b5b0fe907de72d8a4680af17bc02b81f693b32bbc7188a8289ab010c2c580c307160c8c3fa85a9023a0d347098e07096612540758e6883ef07dc7188c3483ef29fc21c83e5070e01f4236824d1b0e25e202bc5ef00be27646fb81f7177e015c3fd84d51872) (ReplayFast.packedGroup 6 0x33ba7b4c3ff10410bfe17c82fe9ecf179c40e84fd0e5a1c8a7b2c80906b93d8e1c183211eb52e765ce85a29ec307bc12c4f5f87d6207a7aec3fd08d93d6e21f8b229eb306ac32e4f57855211b27aac15907bd0ac6158857c9ea723942be4f2f8dbe3cba16cc6d91809089e225879105ee089c16c433390ae0cca7a8c137026a02bc0894b9d89562e7440e4f4f8d461fc41a64f4d8ec21304391856709513d2e2278f4902e62c127a4c39506b93d1e18b87e49e8b10845834f4388260f627a0c72f0e25338e3f98ce29e7f28f46278a669e7b06042c4801901c53cee149872896330d7c1ad817f16313ce61ad8f37881e10440334f3586be0d6c35886b302fe151458cc2c500cd1c6e38d82c316322e6a799c29107b20bb43924f3187b60f840c182b700cd22ae1d688ab17e22882797c72f17d13cb62a3818300cd375e2cc8dd69e57184c66f8b8b1e5310544164f2796161a8a610c74b18413c96708865b0cba15bc0b68872935b26b40098011002a2572791c839062e1fb2790c0290656215278fc05512061d3a78ec6991615268606b80df02b923f64d08013002a004447e4f1b8642332278cc32106f60da278bc57918653c565138bef14553c4e6c1836906d608ac07889f89b072ac46f88a5c85ff0bfc4394b45891e360a005c00b168922e600588b89873002c61c463d801618f25b8c00b16e138d60058e349a73002c69c4db7801636da4e4c00b13912dbe0058b6e91db002c4764bcb80162f2a6d3c00b1b4d2f060058bc09c8b002c7224d79801635e25edc00b17b535d60058d749b0b002c6c24081801602026afc00b1abd35ce0058d72932f002c4cb407f801601fa01dc00b0075020e0058082807b002c01e403f801600fa5d2c00b174933860058ce08ef3002c3bc4cdf8016337a5cdc00b173534ee0058d3a99af002c66b4be380162f8a5ecc00b17b12e2e0058b8a97cb002c5f24bcd80162f324b5c00b12d52d9e0058b669787002c5e14b1d80162c72596c00b16592cd60058b34963f002c58f40678016019a58dc00b16352c1e0058b069e2313646634f0f8a8a1322783c6d91d813c0e29b851e863b0af418e4efd85360b1a77dc2b505293bce0bc84869ddf05f40e6454f82ee05720c7c54f031d3b961ae83610762086276cc58b1be53b560c0835c813b002c04e49c5897212c44e24e8381de18fc2de409d907602720fcc1f903e62c32732c58b0b5207ec6b084b1069a0d443f883271dca1a8442a82af10d135860fa8325069924d60618934994f1bf440c4c4b8f563b7249ac6e3126925561fb81fd06a1254626c8918928b164c75c49418dae136425b84f69273121424087df108924962c98924926b07ec62587f1168524c62c087e2925b06b443949258c6e16f2490c5930c4e16f248cc5930c4e16ea489c58b0b7d243e2b48722916f0c0436d87bc801725543fd800a85a70e6c1af411b872e0d7a015c2d3005500b60ee81d5069100ae166846c80530cb42c887f4803f228c45b400f8cc6153c2be400d895a2c32005c01f124200ac016836107c62494005800d001e00a419488ef023620844ac411b805600b402ec41306c100be078836e805300bc4968925087e00a400f892106f23582014c92506d2003c006800b1216007c49089250056003c006800b005a0d7c1d88ca711e1007e017892d124a10fc73289250642251408d8919005e24b476a801f087e0dec02e802b00520dac073812d034e25440e7401f9db2065408d8919005200ac0cf812f025a0614017892d128a3a0c49c8925087e2504317832106f6244c487800f001a007c00589311de617641dd893511e2162c6f68bc706d23774708822710e53b6601789451d06046c48c805d005600a400581cf022604bc0968ed5901e3bca64fc4d9193d3b1e1808ec38af61f02732c925128a046c48c8321005e24b41bd805d005600a41b580e71cca04ba6f6c3f71bd93aee1fb8349054a11b2732c1a7039e06544a8c191005e24b4492837b001e0034005846f12a20f8c7324e83801e00340058e829d3317342d949458016003c006894512ce3a0e3fc890a9ccb0f6c4774e47914608da6e4c2ed08c532061fd843f06420dec1a48369049a32024a2cef3005e24b4492843f001e0034005811b123216d42ed8945077623c4190837b06d2329e1158efa992f089c1b44c8187f611b262dc29707bd2fde190837b087a03dc1b54bc787f2391a4a8c37b086a2fda4a2c02b0052002c494c133026e24760c981128237003c006800b12162494017892d087e046a2e9c3fb17d5046e017892d00160034007811b12b20fec2e98941036a24941bd846e8237002c007800d1e06174c4a08925001e0034005811b12c6180c47586f58b26189c621411b924a03c4017892d036a0dec061811a8ba7174c7778eba8ba700bc496800b001a003c5f68958805f2494007800d001600b449489551a0a241419085d312b200bc75d85fd11d616346e487f4805f002c006800f0ba625644aa8925005e00ac37a8efd11fa16cc4a0800f001a002c49a8bc91e051bd64a08e650dea24642ec89351e0e24c237ac62f001e003400580f11792258c3018ca711d5174e006800b001e24a44aa89250ba6258c006800b001e00b468289051d86325c2ec88fd06fe25042e589390c5e24c419086f511e22f1c021862f01e2))) (q (ReplayFast.packedGroup 6 0x25ae309896aa10311542444b0f968622bc2d68b0f0b4541fe58e841f0c1217f4473844f02ae120c243839f039941f62118771105941ee3f487e305b60acc37c8318a0f330f42d1858d155541de03390470fbd41d683880dd0a86338461c9073841e0d8a838c0dd1d31370e09e8dc2a0df21944468144a0db0e7c1bb506b87e2340a070c5b31aaa0382834c23f06ed419e2d089f8a0cb14743915063889e0f6a830c2df0fd1417e3f587e3057e0c6282ec89d10d1416e28e9004a0b30054008801312cd415e2a38066a0ab060407150538576026a272c55b09c9414610a8b190d6941362a38835209a121c0be8067209f0ae41ec504d8a8e0afc033904b82ee0f6a824c3b709061214188817d00cd3c363cc8f0c8fbf03641ae47d58fbe1f54163504788361064033489b87f600ac23683491d76093411b889b040132b63fa868b1959411620a8d36a07b2f8c81e9043905a185461c477b883a0d6c41682c30a8e1dea820c8351b6d40fe102835aa07b1dbc61c503b989a0d6a147c28f002540e61ef819b02b940de205840900cd40d620b841500cd40ce280887298fb0d6c63e83609e5720dc795503189b218dc5444f57855e3d5a817c3810656088c607502d82ba019c0cd8415050e0f627a2c7a10f460042408c8111e893cb64088f2c9e6320447984b1990222c6279cc8111e713cae4088f2a9e6b204479a409d90220272005c811001522e640888b89873204461c4b7190222dc2388c8110e2138d64088e349a73204469c4db7902236da04cc8110131272640889c896df20445b748ed902223b25e5c8111795369e4088da6978320445e04d79902235e25edc81117b535d64088d749b0b20446c24d73902235ca009c811002500464088010802b204400a4ba590222e92670c81119c11de6408877899bf204466f4b9b90222e6a69dc8111a752f8e4088be297b320445ec4b8b90222e2a5f2c81117c92f364088bcc92d720444b54b6790222d9a5e1c81117852c764088b1c965b20445964b3590222cd2024c8110091019e40880669637204458d4b0790222c1a815c2af0809153e1ef83d90336153a814c58f0b222c9a813c7590e4d409640886050c02019a811c17b1c25404e1cc80dd20254086434813b10e9407e160821ca03b204461c882d20370b0c1b04e759022005473a4ded90a2219c1928deca03320441098b3f0d66151458c5017887e29fa80aca4904562b2a18dc67f0a7e0c6a79bc8111e6d404e4088e1306be22e4808c2c1030610b2807c2c505860d8a806c0d907560d72805c811160e1c9273bc811002a39da804c1771f7d34f60d18d3ca00f2044305860f00cd4016394872305ce0a5243ec87d110d400e1728294a00320443038609187234e27ffc811106a369a7fec62f17dd37de1158df6994f0edc41f8ca68ac31584253851e9ff7006c28c82969ff3204428a85ff00cd3efe0cc8fbe9fef05441ef4ff585161c927f9c8431e8d226e44f889a92df21944348871113a25bc16a4ff1839619fa780c5ed0bce0634780410b821601fa7f7c19f01693fb6396856d0fc50ac63178c510b1630f461685bb103a208461984b902de13743a682b08a6b156429a4feb888a0ca41b84fe981fa01fa7f3c05f14453f966608a369fc71f947f0c2b306313f7e4088671039234ec3f44fdd815a05127edc2710e293f663c98a349faf0b041ec4fd589b23f4e3c98b948e37204428e851502a20564033871b01013f463c98f729ad31a0c6b44fcf89b22e527e6c4d90daa2e527e5ca23065228827e4c5390a413f1e313865a983b0dec60e4fc594c607ec5034fc380c2188a7e0ca690e82298a7dfc0b302b53ef636a86d3152518f640880110c7901ee340807a961f163c0fa8b0e885710ac2fb81770a86188a7ddc17f08613d6e4088013002a00444ac4e4585d636764088e449b1f1fbc6c74d6b8b163672018c24b006101d619a807499670e0c7ad47af8e0e35aa3d6c73b196518763d680890f5d186630c80630c3906de6de81b69e431fc47904fb98dbe30120fcc02503f1271601289c4988f00dc6234f4d866a00c2713c7571c4d143e2878f4c9133024444c4e21928e38827a0c6831e81174e1c485d29bdb0e1c6f645ef8ed617ba75bc6e11d6d365e24f8d968ac715a42b149738dae25ca797c6831e5d063e04a818e9dbf0e7476f49d9892227627b7c5611edd3bee0f48efa9f6f20440098011002a23da7dac8110026004400a895e971f20445c74e45802639127d9c01b042d3ec60f784ab0d6d3ebe2228d869f5b005c1068cd69f57162c5ce4c8586f632127d4c43f04563c62604c1ad18113e9e315865a9f4b1e143dd4fa381860dfc1a64fa192f60f627cfc7f1181d30363728c0c92930c844a44f9d81860dfc1a54f9b87d63b127ccc0dd1f2f0ebc1af4f9587e2207a7c9c2131f230ea41ad4f8f887e3c627c6c83f13a13e2e0f482189f1302dc1b14f8785261c9268dc0dd06c130a621a8c2888eb011405e8d1a859f11bc23a82cf0609348e69185a29f0b0c841b64f838d0e07543504f818f1e1eea4d2c3f3134935161908d449eff18bc7024f7d85520abc23a4f7b8a5e198a7bcc2a706093dde34086c492b71cdc341895b0d420f8c0f7835a9eeb1d144324f738d023dc636b8c689edf129c2734f6d87f63dae190834a9a2b130c68a4cef89b2) (q (ReplayFast.packedGroup 6 0x1be44008a9515c62bb455b891515a13e961b9835e985729ac6488a388ab7006428e914c85a7451c35685430956156c0d182d309863e9437b86fb0ff230ac32285ff002a019c17282df058e458c3fd904708b930ae0d18c2aa2e720d45e650dda1ba41ae02f8a6118ce29627d2d06b1f4a45c63689124a2df1914334866720c200527d2d14705a6156c0d186250d5a193432180150a7a0b9416f8fa5163a0b1c414906122db2a545768c6715a13e962ad864320d6451c8b690e30df23e928b6d14705a6130c2a1855b0c86188c35688b8a0d7451c2ad86ad0a861bac37787fd21de068c3ff845d22b61194823865305ca0b7c1638cdb8bfe019a230ca87155a2acc5588cdb15690b4e2ad81a3228e1ab42c485f90b62118437687f90ca6439c169915a88c31b448b7912522de16242fc86030b62451c2ad86ad0a86193429e906b03461be48b68460a2df16242fc855b03461ff432987ff22b5156e2ad8019094a45328b1d161187a44b26c8ca37194628d2488c36106b60e6407148b98302060c1b0455ba28e1ab42a185890bf218142d885af0c06156c8b186ed117211748ad847709ce244487348b98d5a22e437d805f14ce29b46518a68917322e46c851638c0616c4356854322de41ae382917108ba458c835515b810e456a8b8c11b20d545be2fc85b10d5a1bbc3ff845d22db11dc871455b8b1216c48a385f90d5a1b4437c86eb0dee438c2ad847708b9156e2fc90e30a8622e42fc86030b5e18142ad89112249156e27380870ab611828b1d0472109458652d8f4d1451451e8b19161034617c48a3915d15fa45ae2b48014972f0a245cb8012a2d30fc41f58a24a2cf298c8b2cb7514f1458e8a985f922c2068c6b491631857194c0448c2aa2c71fe46b4446188c2211c830c2ed20c145862a18e9722c213226b4d1530da212ac3018d68a2c300648a6515f907e093a8aec543099124468ac88010b8e24440cf915b811211928acc5c71f7e17da8abca6d14aa2a0c5728977143d3ac687b8eb0a29b45342fb5155810e066c48885f6a2a7150c2665151862a44128a7caa7187a2ada758c81d1d6145360bb819b02b5452e79b8360a293294450d8a7f190228da880cadb22022bc28a3c2ed0e4545164ae8909003a23c488688f6a2870044485506b94d62ba48358af0a2833edc82c801d12123b04483513fa08e31fa45cc39511720d6a27bca9114322b7c55984f713f544a686d858b225144f65758a5515ca313c50f4fa58da23e92893cae9224e2bc279fca651e7e281a89dc7ff2273200489251378b0e15aa29bc537094a131a835caed20d628e27d2cfa515e1360e5228d83141d44d65678acb159a29248868a12a267411c1b0513194d628e419183cca25f29b47a68a3aa25b29747a68a2aa2572ad485085c2a2531cc45595127952a2b445718cdb15d913de26c84f6a24b2ba454a8ab7218a2b8a891d0cf14ba28f4890ca5914ca447e6f989e8a23b2a8c54c8a8515423c1c5524fd394e629bc53d8f0714fd3a061918e809abf12ac36886531abe15a42ae84bf00ce1fdc402824f1fa5381e1158e06a237244425280829f8b3f1451151198d3e431a88bc4ab0da235a27eccfd914653f5656d8ae9152a2adc7ea8ae2a22b28ec55c8d451401444e575879315c944461d7835c8a7b14f42c2510f98a22ada886c22b1129442e529837b150144266018a52a20f0c8c728510590721fa2874c0b121d1440e2c58b54a203330457650ff8a7a133287cc6ad21f143f653c83fb146143ee5708a1b14a227f431c8ab49f4b2bb45718a9515d22b442bd87311f4943de6ac90f715b943e6174828d851a07b287bcaeb0e5e2bba87aca1515aa2b5c6278a4aa1e72a8c5218a9f154a2a8450687871ee543c617682e50e4943be50e8a6b006228e2876c8430fd143ae5318cc114d143a60b9815aa1cf1b4437d805f14b2297453290c514cd43868708a36a1cb017c53650e380be29aa870ca33145628d47838a26a1bf1a2436250679596299453d9067146543765348a7f146e2b3c2d089fca1b72a942c58ab4a1b32a8c3448aa0a02b405450950d794b2297453290d5a19e2fba869d04721a30e541ad50cf94ba162c52d50cd95222fbc55950cb98a6432686390c393c2430a863cad7155e2b5454690c589b22d8a861c6a30f5e28d40fd8a189ad32ba456d8d6915e1430623d84790fd142fe1d58e12a17b2ba456d87af15e142e64f090b89cdb39b457450bb95ae1e4c56a50b98d462b6a7e9cfd3215140fe1d8903ea1532a5c8548aee9fa727846ac8fd30d3e2b5c5578ad51e0e2a3285bc3b106b53f4e5708ae715b22ad48508fd298a72b745728a1f18a628ea85ac22b1eed42ce55c862f15a5426684c8aaea1632b2c3178ab0a15f2ad43178acea15b136455950ab94f62b2c50b8e9b13f142a655c8aeb1e0e2b92853d0a10b7542965708bf915cd428e54b8ab917de2b92850cae109b22a4a758caef15d63ac456e49e193c22b5c3448ad4a13f0c44382509d956e18bc568509b86220b1a84cc62f1591425e1908368a12b29045288a4f149a336c5245093964e0da273ac0111ce939a673488f2a123151c391508f80ce14546b9508d8e4a1d6c69d8ff79e6e3fda845c19f03320f82844c2e908c502ce0cc80b30225421e0318065085d3fc64218ff0a10b084c841c3a906c5) (ReplayFast.packedGroup 6 0x29ac6bd913300bd35ee54a8aed15a215ec6bd8801236d35ee5688c33156d09862a1915d0d5a098437c85890b6217e45358af100be44cc5dccb75150109868b1808d09561b445718aed0b122a5430290250bf22b442bd8bb9108a1c145788a6b16ea2a041888c4d04c12ee654a8e53156d09861308483076a07346bd80871772139c2e3519da33a208248acae515722bbc5698915152d46768b4919d1445471e8548cd59042207466a873114d247165ba8a7e8ccb313c33251c39ffa29ba8e0cae916c62b8a74eca6715d62b3453e8a191d3a27ea8dfc7e1091146f652c843914dd46ee84e910f95c62a548878aa6a3730f8c05b8360a36f29ac50e8af115da2a047cd8a52a36b29a47a68a36a367299421c8a7aa36329243178a44927310fc52b42619272098424351af952a2b8c7548ab6a35b0c1c163490f8a36243a856c39706b536c656f8a911b6242b427a43c180920f0413251ab9562310c4fc51a99566310c4fd51a78f820aa43dd51a5992229728cec3fb14ad35065208a49148a15ec8ce417582ea35028d1c3bf0259468652e8a4514e610d46c1519f94822fbc526519d9482394c526519b95422a645f78a849de705fc77951999b7a271a8cbca6b143a2b8c540919592ee294a8c9c483090e0ed468041ffa0ba07fa8c5d18b148546461948a52a31f08cc8c6c0f5188d02be057803aa31710d45385187878a263a8c2ca9f2293452455451818e460b9c3944e6980223d6c0098e6884770a14040823b03d93e563a08f94a2ff083c1ad516f949633045285155998229fa8a9d10b147145266608aa4a28b2b246608acea277295c21f8a3c851f0a3c3924fcb85121ca26facf731359357e74b87030f3e1c8a632cc651f95330e2228a42932729ac6758a52923b2a5c5728baf1571171609b8993123a04ca169c01102b5086e5368ad3150637d451d408d89561b442a182d3011a171425284a322d6455410d86ad09861bdc37686fb0ff6187466180611abe00542318d510812188c32285f70ad60f5c2b682c705e21fe4766509595c22a4c55a8a5121b637cc4fe4ecd9d9a36566ca87890f0e2b7a766c7c115c22a4c55a8c8715cd3656570879315cd357e84f83e3082a1fe441090a899872c740338151030217fc2fb914b0c4a44d489e8d9117da330c22880150c9a447461e8460998736548a4421b85a617148b5808d22a6180c10d90f70fee20743fc90a884370b4c04685c522a61fec81285b10bf245ac8aa801b0dfa330c23184091abe086c6b4c3ad06b9357e8a9902505a602342e287fb22d6455425284a30bf2330c23187f90c06181400d80191abe3b32661c8052301316e322856a8b8b0234169854307aa17148ae86ad0dda36d48bd90248b8b150c04683d505a610cc368915d0d5a1bb437d8db50bf216c4301902522aa452c3fd85c508c6102462d87f90bea42a487083df050e451405a80e7226a4254190836b06fa283c5058cc31435316e36884330dda1bec30187fb101a20148128463081217e42c38c5b0ff242a48708d690c4a17cc1ef82870566451424580b5034e039c84a91350642197c1b88db108be08ac6518a1a9ad318742b58c2f002645122e2c2d30a8645743568db50b6217e42e2917e98b71fe427443d58dee1322046c2d3011a12946b486ad07aa2c742fe84151796316c425847d058e0f5c8b74c5b811a0b4c8b591551ad21ab41ea8b1d082a427c00a84a3094a1b4437591851d990f560468d6909861ab4169916b22aa12942a184ab0da2316c8c385ff00ce44ec1ea914ea13f0b9416f82c687ab190c2fb83d707aa0b1c16f87fd213e118a8c4c73114fd461e311815122df17dc8a1c62522d9316e6b486ad05a602348b59155094612942a18c5b0bfe019c8b78ecd8bee0f5c1ea82c70fc23b3262dcd690dd6150c169808d094a45ac8aa84c300361b44311806102a2060c2fb8c5b2286114400a91858c9a449262dc45918b545ae252872921e22bf41eb85f7034645aa6b4c08d094a0b4c8a9902521f235a28a1c8472302118a87cc28b0e513b363ea82c720c21f446a3c56b0029023616985430b12180c812808d172e4574377917b22f917161698543011243e40408159016a17146174b978df21322046c5890c0617e481282d30da23b34046845108a61c148c28d47172e450a8c2cae9152a2bb45688af10f0e1cc4602408d9d9a162481285f905a6150c046915d0e0a1ff48c2828b0d9a1c928c2d17f2307118c8aac1a322a945fe044808521f2194c61780809d9b162481282d30da2457435686eb1d9a113c2048315058e0a2c5748a1d15c63d166278a529d9b162430182d322ba1bac2fc902522c61b4442391811d9a200c22d912505162e5c3928f4512153b36400917f1d9a118a8c0c0890a7a41828bfc80108c6067c0d185c6a2fb2ba45768ca315e145ee878828b0e4a1ca48bcc51b0f6145de394914787ae17da7d2c19f0c79156e5748a1d15c62bb48868a5288ef2c7420a8bca85a7150c8a386ad05a643c42ad91631f4a1bb437d8db5009617e42d887fb08ba11940cf81950ff211dc097863980be158e51e8a071446299452e863913d1156e00d855b0ac6068c00a4fa58b1217e47d251758be21c8c2b487b0a2c716bc2c44fa5a28e1ab425585890b62180c7d2845d08ee45366158af09f4b1b447d290e30dde))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4301808d09561b448958bc0807f00fc2fc80790c06409414c8543011a1b4435684c30b0e476c3d7861d17a605642fa81570ff213a41ea856b01020a0c14683d904420f8c8f143d58c3a13a42b58013228101e601f82990a861bdc3fc83d500321bf40258e970bf2180c81285b10c0a16bc04684ab0da217dc03c8d771f7e056c0438085032214f43d9812f22be3a726bbcd0b219501e601f86f71d2e0a642fb85430dfa0f542fc8603204a16c40468afd1622460487c87a10fa20adc15a8015032245b41b08078922b285c8fa8f1280f34674872403f80f21bfc03c85f90c0640942d78299011a12ac36884c323b61ebc9008bd302b20074484803f194624523d7d0dd21f101e630190250c0a16bc14c854309561b447ea8d7700f21ebc252915921f242f25cbc2831a8d1ebe7ea85431aee20043019025011a12ac36891db23de2e5c79885f521f21eba6bbcfd50bf2180c81285af0532150c04686ad0df2130c8ed8801228617dc0ac8157007e0a1c0f690a5048e211c0448d76807f00fc01d85c6a28717d47984fd5a28617e436891c51faa2bf43c1909d235d47163019143011a12ac36891db217a44ae812828b2255450e301808d20d7130c8ed906b15e231341ec512ba04a1ca486ec5f517a5429618a9037058d41ae26190250a860a1c798815912153cfe37b84cc86eb286c5708a510456429214cc2990ff20dd2758c38b169d392e81b83dc9783278475849b995222b7c6288aa28cd3296452d8c5114c90dd62a186690c060dd426644f7906a2f021bac6690bfa2c748a1801b0032358c301860906ea0a64312854309561b4435686ed0df645d402589b9053645cc725831f058e0f8c61c80e51e7e13dc1d3812d01ce41ac89544f79fa61b446ca90dd09ee46cc8de8439190e29724dcc669163a17cc0468bd28cd3150c33484cd05321fdc4dc4fc1903a3f043a091c4a2db121c4098480937326e4812866906ea1b446b2916d13c242a49048bff218d450e2f9808d228545b62f88afd0e4e0a2c8ed49b98cd2150c2fc84cc8cd30dd414c85f10c4a1bb43348d650e4626e28a1cbd323b519a614c86fb0dda0dd42f88543011a17e42ff86450c8e19a433584c700ce477400a801b0c3a450c8e383070ff6121c12282b705dd450e37d922e86eb0a643fc82990dee150c2668603204a16c437e86f109561b441ba91d321950dd614c86f70a8613342fc90250b621bf41ea86f10c4a1b4457e8b110f060a2c15a91cb06e944d652c8a0b151e29044bb8a6ea21f2b4c5308b7514ed0dd602f8a592392297214cc29906ea17f48a1492d91062ab21bad16d0a86133489a8299163a48ec887923105920a742fe86250da21bac5e189531332276c5688ae915c62a54540868916ba3844726892d0cb90a6689a917d0a8645b4266923d221e44d491d92310a8645b4311818302fa018400d85f3011a0f6c14c83752439443e2a1916d0c4a1334375910ea47b12ac321914f22db180c91d84c3222e44d691d85f1230244d4312916d247617c48c0923115fa1e0c31286d10f3e46ba91dc08d23b6150c2f98f30a47329b455c8a55155248de1948e5099db33b450f512ba1b644aa91ac0e3131d48ce1d6835aa46319343278014a26b191432380149fa73f4c53e49b98df61fec3fb86d1227a26e46d8d0f7103926e63689135095636c44dc522b880e0eb4915511993c24462917c01b0dda13043fd861d048a019c14182ef245b0af41ec522b87b20b6c24149359522286451a8aa3126a27ea914c6ad098246b681b91ad00cd489e18784869d3b1fec74e5225953e39445575223a06e0f62910c7371ebd487e18b839d090148765358bb997722bc21bac6f90dd60c3c24384810f9a0bbc1ba8244a437289421f8a20a43328a40fd8a0ca42f10248d6c28323594856529843f1501484e4e689eaa4232b54546920f955e314454f520d95d22a545718c87156d482e6ca87c0a4132b7c5488ab3240f36545d75205949e2acc4e689fa8f5f43d462987af15d135de29e8d76a4030a1c1ec83e32401480e527843f14f948065748aed1a062bc26afc6f31abd301e1be8c06a3ff1e1c3de50ab95c247d485551fd86422d528fdca911ffa2b328fcc787188147de80b8a50a3eb29ec21f8a4ca3e7467c52251f185260f828f7d1db011a16242a185b1204a342e79b8d0b229547b620390bea3d729e439b8a7ca3d30d84095835a9aef004c1468d7705ba1fa28f3cab1141e2acc7e88a44a3cb2a845068aa31fa2290a8f1cd9523c642a45fc8d0315c1478e5488adf1566478626c86c8851b0a3400951df9e76020c8eec72323021ec26b1c0891ac5476e130915ca3b30204041807f1cd1475e5728add15de287c52a91d58f123dca8e9c80d23960b041ae4e9da27a3a743d790f4a21b3d345184f3f9e7e42866d88ae1142e29ec7628a4c9b6344d46d88b6317f244348508ab4a21b3504886822b09b2283a130c2610df61bb437b86ad0da216242d885f923961fec3fc8c9ea3a33d345198a0313ca28848e7c22b070a47362228368993f44b402f8a59140e29945348c9f1479472e406835ea3933aa453251b794fa293c56f89771431458e56a8a1714f6362c51950fba1f628da886ca91221a282a6bdc36106b60ecc071426184c2180c2c442618a86457435682610dd61bbc2c485b10bf2) (q (ReplayFast.packedGroup 6 0xfe36884ab18e200fa6efc2b51f15307625c874b0d3d2f365bc87188ccb113c1ec455b889e3f0a14dc06520a104fe33290e521c60a6c09f875f0d6a41b45358a1d0ab602747df805e8ab729ac5768a81225610e42ad8ddf1471156e160875f041a30e428a9004827f04fc3689138827f438c6ca829b0cca43943688ae315da29ac2ad8ae914a611141258689152a47043628d091d2a134c26b813f224a084c35a413f846629ac4ed899912a628e460e8a81179a20ec568857b0f82469c18188b3116a21c44278867027e0fbc8984c1d86523a0460e818b01522c9a895cbcb0bfa212a14dc665053644963048b70a1c71994872876921c63efc35a50e38cca17f43b4829b0df2438a865c51d20d617dc0bb8e348ccb199457690cb14d62bc48729125229a084c89586b50e5a3d7c54089c987522722895caf119462ba24e4c21313921ad2893c0ff0075449633287048d571aac3b08b18a22f03641b149138d161b0a332c6650eae1be486590e5222e1ad410a820d200a145428e8067204a2a9c5718a1d152a29ac485814f01a602d4073912510022adc26c8912a24b039c5718a5310060ca4115810113fe0e141b65117a1964532872c6a9007d437681b9062a1970a6c396881d15e142f6204904e9faf30145694fd3a1523f4c58190e08f5f13645f786c70b16351a14dc08d05363f5c35a8fbf08ee42f458e917b0f5d42f637c87cd12f61c92850c4fd0e313f5e14d808d0d6a3f5c836c21116393f5e33287049f7f085458e429b811a0a6c7eb90a120da3efa850cf3b05263fe428a851b0e4a082c03387b102a243c48f84fbfa0d63efc485506d921e17c48ee4fbf82b23fc42fb917b21e2145428d80671f7e0042835c51d09521c8c2b391dc9ff33cec14981ed0a361c9417587b09faf0a6c7eb8cdb224d3f5e7eb808d04221ad27f8c15917a60f6c2fb902519b6060c29c86229faf0a6c3824fc384e20f621a9c08d0d690a6e3328edd1dfa1be40468fc31cea055c0d181a10c9e47c4121829b07b60d4c35a429b83461ad44bd829b042d0d4e1a9837710053f561d590769f87199476e8efd0df2023473a81571f861ad410a820d0bee3fe481285150a3a3cc4311890b1f7f067c7df4fc39dfa3b7473a86b502ae25ec394851512f63f0c033818307bd3f0e16083de9f7f060405a4edd8f463b7266dc5fb19b53d162e88ff09e7f3f5c10b4efd8a361e843914e9d889e41b2713c451244d1996332917089ff100427f4d77880220826afc2152295335610a86b498b70b0481246658df21b445718a1d0cca2ba24c9c0651f8517861ed83df05ca0a5a2b1c24f00cd0c7e160843085370b041ee408d807e1fdc0464299875a263a092c01502ae17da046c08d0c060492046c03f0a8602343fe91171abe13342fc8a9515da2b4484e8c66811b02348358125807e12ac3fe914e807f00fc2a181250999098654083fb147104964c985fd007e049413082990bc2182425285f71f7e1fe42a18f3f09ee1bec00c815b010a0c7c00d8191010e2c7435684ab23ba0a6c16383e31872039402586d110161fec09790a10ac5264e2a18299007e049413084a50bc23cfc37d8019011a1b442fb817702b6019c3118087032247744c988410636205c24282bd0911264e3fd8cd5227919de40588050635178633b85fd007e46ec2a186ad024a098400d84a50cee2c7400c8609053217dc0ad8087010a316c0c88fbf027217f4251803f22b220042f08bc101ca264a62dcbc316ce1c148ee83111df9264e62d86f9109620b41f1899298b7012c8d14bc1987247a25cbca0f15622acc522822b21bd19de0928261094a0a642fb801902ee056c043867723ba45f233bc12504c2129414c85f7003205dc0ad8191007e150c03384a30d5a023436886771c4e2bf458887d1056e121c90e46778bee05dc0ad8085010e1ecc892854302ee188c0338fbf0b8e19dc33a85d1049e1fa479e8af1057a0d848ce412b953a15ec542412582561ab401f82990a86023409286fb1b6a14dc00c84a30ff617dc0bb815700ce43e43ee8b97082a20145e54b9782ee0064072861d00961b4431187f901660f5481b91ad002a15ac2b686750cf604bc8b6909505e2482a3eecf371af50f561ea90a8824b04ac356803f0532150c0928b1d0c1217f420a8bcb109646b429b84c70b0e43e4251861d0bee15ac0ab8014824b150c046812500ce05440c183da824b023414c803f0a8601843118537098e04ac38290f90c3a2f4c0ab8b970032128c09287dc972f128c0308543206e48a418880150ad619e4488c67b090d1f7657883d5904220746c88c5b07f64622095c6f70d5a00fc14c85430a6e131c00c84a30bee05dc0ab8067024a0f5420a8bcb0fba1f345cb87d4824b1ab479b914b12223ce4071812b024a171c40143d5807e150c29b82990bee05dc311806721f21be404686d107aa20045e0913d1aee29ec5f68a329aef28747a28ae89a8f28341158a4298b728d45f68a7c9783210c18a9037090e120c0e583c287ab00fc29b85430532131c2fb817700ce43e435686d115e20f543c1920c87ab00fc2a182990bee05dc311806702ae128c1ea87e1002a0a0c62682c68fc3160462d43d58fc20c246a34079841e0d7a01fc299007e01e4301860509561b441ea91db003212942fb815b010e47745e043d5807e) (ReplayFast.packedGroup 6 0x99601e86f70da2099401e87fb24e148865548a7114b62a8c9108a9ea4e300f437b86fd0da21fe4935525b94e2496c52d526ba4d649ba861c4b7218549be9348b969987330c52d526b93c249ac5d7926d94162a446278a40a4d749943c984d9143237dc5275119896e4462934c7931565499e4f08baea4cb1e4c54852638f262a8a930ca6d143e2a0c4bb8a5484cb278456f826515c9497e5d79134a4bb29c492dca4312ee283292cc2bb0582121a132cad515420994547525796522df292ac37d1471402680485f6a4a7084416351cb818a472a928c0f506d5493e7288ab6a49b1594290411b8426046a5a3caaf156a3d0455887851569145e04380190a2e056c2fb418788da11bc1658187168d492e51886811465159e2b385650952020a924c68b0979491e8d28a2a98ef1a2463b524589ba2c6e26d8b28885b2c6c15b842ca48706540cf81349f833f048b3524195c2330456a523fa1b6305452850918a2a424291ec311090146568ca8ae285a706440b882d2a4771c9477d86b4a46334ec77e408f939e023c4db522f81ee311a914c013002a23ca907d20f15a9435652e90d514b1489e5508a991f9e2a12906c3b50911482e8b4881ea403018481251ef81b24442080c1010075478e0db8c44a39702f44e251b98e86472a8d6c1890371366e6cd84dea3271a045a089c50d3d45061458f5485c72c744128311090507ae17181eb049144fe1078066827f0a4c0f6403d807a04fc37f512b82f205ec1ae50b9956a330455c4fdf881a11448c983da9dc70e7422783769c671d6c8d64c17843207a48be4ba385b61fa25b9c2e507b5243618787a31fbd242e14183d8905f005448647d5a06e114424341d79c661fd2037c01701c500f601e860300de44ac09f803d0da2075a1a3c8a916f1075e5538ae9152a2b6c57189db1332254c1258b1d053a12dc4f090b9182e168c5fc91db03aa3b4203bcb79180101be54a813f15b601bc01e86d10c0601dc55340a788723a0203bc4b713b6254c383881b0f6a2c742fe829d15a2348c2d68e110cba05ac3a8406f807a01bc2fe909c80df04fc56d8ae3007a44ac54a86250c062a9c25b89db1332254c12586d10bc6181c58e85fd053a2b443198635121629ac03b806f086610e42228a811746294a037c6810d4616b42d18f77014e1fcc2c781d703aa215c1a380c500dd01de3128b1d0bfa2b4431a86330c0e1a044ed89990eb21e0c417879d0d7601dc57f8893121629ac54a8603154e12dc4cc89530da21f5451c83230fea3b8c35147d5921629ac2f18c3920fa083c5e190ad0faa2a045298271050a0ca41e883cb02720fa45b985f7028e39d428e809f00fd242e189875922e21054485510994ba0c8c5155083950e18bc5454ba396ce0e745d1403d827e00f456d914115e130ee5ff8ab289f32ffc54842658e6e2fa204ac4d9204a0a7475485c1104219743ce81891e4900f604a912b15e22b8c09f8adb0d02099453586d1204a18043028b750eba0c4c540808d187630ac107913f00790256368912b15e22b8c09f8adb0d02099401f8095204a20843ae831307c6242a04ac6051875023e04a808f137e136427c506589b235fa286d03720a109963838265027e44ac36885e312a626644ed8ae315b62a545788aa70d022d748328a39094312dc3408b43183a270416b81f510ca21a42658e2f0a1a1fd4193885509a61282832caf1154e4194553868114d61b4454a84b7168607bc5ba88210b5a2a041f180b7210541965789143078e0cd43688a950d0212dc4ed89531686307434f81ef19b62b44410865d0b5a0f8c0b680b720560d8c0da83af13fd0cfe19f85a887830c5c1d48843208e120a132c13f15b62bc48a08af1027e2b6c5718681225646e41328c2b14721894812875d0626023483291711216294c1f1840905820c845409215221644243fa85b706963c6455b80b704423a641e04265a372409489591b923c629ac578813f15b62b8c368829d0eba0c4c2fc820f011a2b4484e907100923c1475086350c66276c4cc895310ca21c43ce8f77044208cc132839714a5478e8a19024a3732a9c5788a95027e2b6c57189db1332254c36891b923c628e28f4c75d19b5478e3408c1d0d0227048edc4b7161d472e2d685a3018a30628dcca95027e2b6c55384b715e22b8c34086d1168616b441081ef2371450e3ae914292170a2c7aa820312153966207917e83af1fcc2c88ed103aa075c7bb882f0f3a0f441e5807702d239627c4c1ef1f11416e00d905aa393210c5b64c3b8a3a12a461d8d72807b083c6268203010200f2101c20305120b1a8e2c04509f547061da81cb091546be28e897e9f2f033c7cb48ef96ea29ea01ec8ef00fe020c01c803d16ea09941d48fb4a35b145479d51a38a2a46260c080669fdf3fc47f78010a2fb3fdc28a8728a2e3147477e8edd0249456676a8066a29f05442fb4ff79fee019a8a6ca71228f2fb45145143881e0c4c145820f058d45065ff8ae8a0cb45047f890650f421e8c73a815717a64092832cd8520ca242a8a0c45b08b239d428d87a1228e1c9a89ec79b09ba1b0a89cc1ad0cbd44ae09f8702a24b3cdc82850e380be298a73bc0111ced41b62a686c2a0a30f6c1ec81511eb93f0e319863515fe3da4433422984521e747bb4f5d8516019a01ac037006a1b1a638c2fb1eb9))) (q (ReplayFast.packedGroup 6 0x327e03c80570cd34904572409586fa0e2c4f34079923a00f404a86fb00f2015c36886690bf21fec64f4669807a025437d807900ae44bc03c803d012a1bec02580570da219a493a90cb063646d489687891fae3d345038a3d223e2962865d1791e9a432c52c517998ca4744511431b9082176c0e583b90636021c7a851638df63d327ebceab144519a602f912d14c218bc3344095807a1fe404a45bf952e1e047eb451783ea061a04ac057012a2bbc56e8a971e222ae204ac07924ea319402b90eb24e21b442fc8095151a292c5578517088a16fc3f78bae812b330404a4995827233aa04acab5129e26544eb8a93215e0254567515da1d6330454f8a8d14962abc28b858b088a16fe26c8a4b139626244a18ddd0b7d403e3408c949a4b2a9493f8ad896330ba412447818f122bba355ccc12129145e3c48ad889f32bbc56e8a971a4a2ae2216c5470f0108ee92f8b9680f300f403c80570ff2053c11d83ad238d08ee03c90e50d560a6c8124079807a458c35580570da201e43fc89e1218e42a46ca84f9175e42e203cc03d0762015c03c915d011a12fc3c085b1201d01e601e87f90762015c900851700f24764102903f0c0240948238b1904763f2c8bc842c80f3035c03c90248a2f260c28b84ea9c6f38dc50946ab807a1fe4355528ba08e44ac24246ab8d56015c85486ab007a49c487280570da24a2c948c80d0536336a945d0a7194648269048ab30fde47ea853cab521b642bc85346ab807a1fe4355511f89b23272865ca5d219e447c51e46aba4e2015c0a7c03d0ff61bec02590e5101a202c865829b0d561ad410690050a3614549458067010a020489580d3029e3d44947c11101694a2e3d8923aa50f2a7454c92818c5e3aa2938c03d0ff249c293fccd1152549c69388ab915ba015c57786d10f123f3c54b5271a4e22a7c557858b14c6272c02b8ad91312250c01e86d10f122a3426c8ddd0ff6292c22283290b7f32b42df83670d9149d63fd803ca4e3015c875803d0ff648a66608681247d458e02b8700a293004491445c58b8a3f165469275153d171685c91491982253c4eb82b1159d015e01e86f70dfa012c02b8a65142e17142fc87f900be1fec52682651d0b11147424f27a2c62992742c32913f20e1478945c580ae00f43fc8aa1007a2a3c37b8ad5094312dc61e8ab080af00f437e86f700ae2a5c3fc8ab909b22b743408a1f0ff637dc52a426581ba0ecc2ec85c480af00f402b87f90bf21bf437b84a114c62854557805f0ff6099452589f71357111474244a1807a015c3fc85f90dfa12845058a59150e017c3fd8265148249fc4f6496981e20e141b744a18d0200f437e84a114ba136450387fb1bee28f2250c03d00ae17e437e805f0ff6099494584d9094228144f18a130c5e35fa250c4d90d0237dc3688923135625a49408a4884cb03748e9902480af00f493887f90dee015c53186f7153e2abc2c58a8d09b21bf450a87fb1496339c4fb91bf12ee29e202bc03d04ca49c43fc86f70dfa1b442508057250e281c52d8a5914ae288c7e284b7070e0fec79352878dfa33f48b48681131648662c587fb1f1331943fa498b941e29cc4c58a2a99fb28345148d8b14e1015e01e86810ff21bf436887fb00ae28f452e8a0714b208ac67e4057807a1bf413292710ff21fec25086d1226a015c5078a7317e725dc52240578d02136492e9287175e1e0c02b8641140a339c4f14641928227ac4bb89e680af0ecc02b85ff08591286340803d0ff217ec38386d10bc6190449389af14ba296c867896d14b213646468bf30942288a5f9c3ad208e3e22320c03d0ff217ec37e86d1251a19046488a268c831bf43208c65237e4a2c34086fd0da22fcc603ca0d1486351c5148c0713dd46fe41e86fd00960ee40e585db026a19fc7a8819f237d190637e928f2432283c4f886411455486634086fd0da23ac45f9c4b717e625045fe8a0297e727945f989e29d63283451492191d6227ba947c3a10dfa012c0e585db026a04dc07f85ff01c94a3641e804b075a411c3fd9289251a27b45058a87148249fe078927ea51b015c945ca0f148a3b4c4f852898396176c09a8f51033e121202bc68109b24a2c02b858b25114a2e3408f89141a4a266fb8a429f1312dc5a18f890b5149ee93d835aa50f162c92e528596ea29ba941cb7514e249cc5395271807a49c448e92790ff6062293cca5d14b629649398a6083131ed40c4892f136e2a2c54282b1150d062637e8681031249de5098aad1c0e29223d7c62f0f5d0626368927916ca308402b8ea1134a062202bc057141d062634092770c6a19743d78189148a49fe1158feaa4ef1a0401a822924ee136426b89bf10e549e63fa8329187e290a93bc0351bee1b0c4d5879b10e549c601e86f7151a247484c920e923b1fe401e4265807a1bdc37e86d124e209945328ad515be2b9402f87371ebe49dc53d4265807a1bdc4f086d104ca444c3fc891c84cb1b4401e86f70dfa49c4132927f0ff213e493c894b1322274c5598acd250318bc04a52798da200f437b86fd24fe27843fc84f90e6e1e4c94092791ebe2ebc53952798f261b4401e86f70dfa49c493f89e10ff249e4940cbaf14b949fe3fd90f4a4fb2b5456f8bff15c949ee0f78b429da71114769527980be49de1d6895aa4eb2abc84c8c50a4e718bc62852718bf2) (q (ReplayFast.packedGroup 6 0xe6c8b4836516d2250453c899b1462262e19181f69283173c320839b22d20e944c585cf0c820e940ad839b074e2da41bc883d00ae2fac4f28a271282280a320c5cf06f2190453190cf14ae28f467e83b30776288c6328ec9140d33f68908a5c8c83173c1bc864114f62934558843506522c8c4fc83b307763c9a320c5cf0c8229e45258435065233f41dd8977142933f61bc8aaf164627da320c5cf16d2190453983eb19fa0ecc1dd898a99fb29141948a7307d627c40fb8ed314560ec450746418d022da42c5864107663e225eac7ed0fd61d743d94641a536319419483b1148219045024b6995422da41d083ad076e0ee46328c071ce12da63fc8a5b153e2da452d918b153e296c1d983bb19f92da61cd83a519f9173e0ad883d00ae20642e78b6914ca433c41e881914b2173c52e85db13d237cc3fd8a3c96d34a643fd8b6897770c5c136826f03ce407c10e848b058634b25b4c15b00ae20f440c85cf0bb6012433e8b69142e3a145264b6980ae056c41e88190bb6195c5b48bd5153d2da602b815b107a20642ed80490cfa173c5dd8b69252e4a7494d8c650bf64a3294eca451da6283a33ec31704da09bc0f3824905d60ba43f5867d09114a6e3408e5096d301244f78a431532330c19480f106e208845b48d46a5331fec94c4beba2d20c8c5f5529982b6015c41e88190bb6173c32b918b25322b545eacbd5149627dc76c8a8ca533056c02b883d1032173c2ed92992315451621a9144a53320f440c85cf16ea29cc62a8a6e97d72fac94bc9ed1fda27c28c5ca7113de462c5218a99228b0ca41c18b228cd31b6454645c5a28a2b4a0adc5c502b619a293fd107157117163fc927f02b6171294ac2c100cd49fe5368aa915ba2ae4340858b0fea0ca46e94fed8d0212dc36a8fcf1ca61a7c3c18feca21f02c40b980e282b7056c41f8fd1221e1fe493f52938fe64a4a623cc470b7549fe0ad883f24fd3aae7558a3aa4ff49fc93c5293964a0d72941d00914b549fe804907724d72ae485990e998a22a5a0adc15b0f6a43a2912ca55143e3b4c50050e98ff61fe47e890e9124e26bc52e8a5b14da298c1588a60a1d343a48875163925626cc15850e99fa241dc56e8681247141de9419284a0132aa45ba8a709fa32994477c8ef15c93e2e52092731489056e0ad83ad076e0ee48b1475b9592284c5668fd11491056e02b815b062e0b4e14c8f8b0c450a662a3875a82b71fe416989e10ff6056c63291c724d62ef4912415b80ae0b4c76a86230a8e14e429f85f70fc61fb417087b3010e43a40ad801705310b4e02b82d3062e0edc6308f8b830605f42454c619a76188c3adc53f0fd90b4e3fc82d28c730fc463042d38eb6015c3fd804b05a60ee431c42d38ff6264c40c85df1f16188c918908f0a721e8c2fb900905a634440964f8b838a060c0c08485091604b48ad830f1f491d6e02b83ad0eb6206276ac41b1da91d6e3fc83ad1326012c2ef907700c61d6c29c9231200a460439485f72012005c1698f8b1af604b41f180b724fe49d2948c6dd142949de5648a8b0d0249da93fcc2d10422ae2851d0b3214549d64108aa880af015c301891c8b4329745568a730b4227c202dc4d90af6016a938ca33145228c46688a269a4b34945704fc58c0e2c7461c82c31059247602b85fd00ae00f448e8f1da2e61bdc37d86d11e3a46d48e3878900be281c52c8a611d8e295a78ec805179533666ca92090d1208ea5e5cbcb0c0e30e248ec0570bfa00f43fc891c92df122c8ad8195171d247693a891d18ca015c01e86d119b2092c37e91791f8a29944a3898d139e2a8456a8a4d14662b2c5588a8f088a162c6d38ddd14f61fd41f2837b1b263b9c75d8bf71e3a25ba7e2cc6522f2476c7e2517995c22a9456c868122f1336648e80570e0233645e18f26a4bf29e45318a31159236844fb52019f8a2b52020c5a9008213ea6d3c7b509ee20d46d3872d1b2a3ee28edc6810f12489c922927124be48043a28743096e15ec7298937137e25f48ed5271945649cc513525fa4be489a922d2451515497e34092011f7249167e78aaca40329648838a86a38f017c532510d8f6a443453151799ca22ad28b1d0e31fcf017c7f38a5b1faf281c52c89e91daf12dc46d87f30b45336602b85fd123a017c93c491d80ae00f436885fd24ea3f5c66c83b1123a420c5508ad5159629345478ab1216212dc2bd858b0b5213ec8d58041937a198405b80411dad420e1258335225e420a7ebd275007a015c03c8a6915c22b64340891d1fad420e84190c6a25f44bc19a900110663f14841c789006a29747e78a58806b1e24340808f006a489c36186c516be458c8418a87148249146225163896e2d0c6a0869f055a07541948ed10fe944be03c8a6915b21a047ebc079247d372e03c8835075a1dea66cc03d00ae01e43804c9f94c6281c5338a5706021cbc8ff445f92ee292a0a7c22b0702303a03cc83120fa2c7202bc03d1b9601e45328c9f0df617e402b80751465015e64f803d00f2372c2fc8acb08be015c5728ae10da2053c56f8d9519b1053e64f803d00ae1fe40a74f9598aa2a826e5c0791b9628cc02b807914ca00f47ca916315a93e5603c8ae514ca015c7ca8ae09b9700f47eb8dcb21ca4a426e5c079007a372c03c8aa121972b5462a8a8e9faf01e401e8acb193e117c3fc8c331561) (ReplayFast.packedGroup 6 0x162c018857b096e1b7c23ac99f0b5213ec08b8474a19f3f9c64f8a9f2132419e6288a8c9f8b3f1451b4c198ebe250635789410d61128692f87fb0941236e46d89e795422ac48588a4d0b1646aa46dc7892316279c49b89bf12fa29cc5568a45179e2abc46d83291a1238ec34083e707d230643fa49e78f12279a2d0c3e51909128663290cf1ada12842d0858b0fea1a04833510d8ebe3efc3584dcf93c21fd266ccbef14b12c6e10990b694cf45a44fc496fa356293246dca73155a29144f88383183519a686d8ab513fa42bc6e742e380fa0b8c41988352572015c58e8829104a299c58d87fb0ff232ec1d9866914ca45fc46d466993c225bc3348ab1246e2932334c3b3221a3364369866899b3420c66c510d95c22a9486d8ae725262d5258dca6705c601f44128b1d00ae2c6c65dc2150d612c6e171807d25721fe441988350ff6433c6ca910d197635b44f38ab1126e26fc4be8bcf156629cc52289f1155e3ddc663872f1e820ca41c1823106d603b407482331a4615442488b0093cf279c1d2ca77074a29224f3c58b0c5e26f46198dbd0cba16ec48b857313ce06d46218a3e93cf27e44f389f70da62c6c7bb4cbb953a2a645388cbb13dd44365678a7f13fa42bc6364a678ff6299a7f3cab1179e476c5574fc594d20c8c8bc4a6780fa2c74171882510664ae402b8a671fcd2f0636d8c4e94cf1ac4108805f14ca28f45038a671ba6313a171c07d0bfa1fec03e80570c0e18241718b7116dd0b8e03e86072572015c1718fe707663f145e088189fcf31944f087f922f225bc3fa858b15622abc64fcfbd23b525be5509263153e3ef491342e380fa181c95c82e31f8a30e485b8dcb187220b439690f3177e43d469184b72269117e53c845f1429236e5318a690da6327a171d2b900fa015c63292bb05c6458446d8fe72219236e56c8a3713fa236c50d42e3963a13dc15f82c30c0e2d9c1db82e312de099a95dc9e10ff24aea95ec72f1f714aee63290cf094235b472885a0a54b20c42fe92a4a57301f42fe92b8a56b20c495a52b980fa20c402b92a58c0e182458e8b8b105a0af4715ce2b0fd9433e5308a5d219e4a922d0c5a114554ad6303876916dd457644681469a1f343c54c407d8ff201f26e9cdd30dba1b6450d4dd395261b6c505415b84f6300203ec15b00fa374c1d6915d256a4ade2fd9046a56b0d6c957c21519b54a7e52d8aa1153227bc5218d4701e23faa8aed15d00ae056c03e8dd3075a4a7c79a92af15622ad46ed905b8f1225f44df893714ba20841f983f519462074559872d0e8e2cfc3588869141e085436d8c69044a416c3458967013e2152959c7f52563313494952af80ae056c94f8fab25554ab610990aca5572a84954caa5254f4a1c5424c1f8b2e307a79ac20d1e694a9651e89e9254718bc62152a18d820dc2943c7890db24a1a94fc05702b601f46e983ad1daa1de4311928d8a861aba6e9c7fb1ba549766338a8e9ba701f402b8dd30c7249745368ab914762954500837f1dfd497602b863918ca497402b86391fae4a345328a3d13d23b6452c528d80ae18e47eb858b192228cc510926193ca37cc513525d953229745228a2b13e20fc47ce52519e26278a6e9cdd322b946de8598dea9ba7056c02b8dd314b63eac52e4dd39ba6056c02b8fab14520fc493a4fd79452290c6618d4513dd374e6488a2a922b0c5c169c3b705a501f60ad8057122a29b45728ab9150601f46e9898ba28a25dc5008a1f0766406203ec9151572262c3fd8a8314da28ec1f283231552162c572899d14aa10d41bd925100621fd403e8ebb1099262e3fd8fd7107a245451d8aa915ca015c4c54beb97d6094a4c5ca8314da0f944c58a0124c234b62ed928c922b1fec0ad8fd7233a245402b8d2d14ca295c5348a3d0f1210fc7428a0722471b6c1158381195f32bc634491580ae20f43fd8cf5253a448c11dc7fb047629ec5388a73147e27ac76c8a6e84771fec7428d5b234249742c5823b149a0ca448a423ba53e27448a291b7226a1fc450287930dba08ea94fc9e712ee278a92ecaa124ba3d7c3968bb2a53b176c1d98818a5332fb4511529783de3212129c7570d5e1ac429b8252a51b0eec40c52298bee336c29b876d0d5d45a65aa89faa2cf2cd43bc82bb0fd93f5e7eb915d95ca44869358aa8a12b3ff454b501f8f061f027ebcfd11a5a49e2742c3b1203134b602b815b0c82402267ecb7514e533d63ab86af0d6214dc10a820d20092fae3ab86af0d6214dc108820720092da629b86ae93a31fd434491b692cb083459949418a6e1aae8c08efb0e5119065ba85cf9f5629ca250ca9d14e228a46d089ee874b45144fa415b8ff20e945548ae515ba056c02b84a115de1b4c27c44a195722b74572883d1fda2a5a1d2c7f9074a128456a87fb151a2b6436c8a6314960ca48ae44a18b9e2a842508a8e8c7321042ed89d08b9f1fec0ad85cf10820e9402b8fbd0c7220641d683b918ca457484a46398bb61aaa2e7d167074a43ac1d285cf15c233d453d45cf8ff60e9491443a79982436a1d2c5cf06f22da41d283a1075a0edc1dc87f918ca0e9c5318a3112ca27da1d3cc6513362fac94d8a2b0c72283a1d2c7f90b9e2da4320839b074a0e9c4a08a6317d73f5c51149418b9e19041d383a507362da44a08ad5133728cc50b89f91dae2a3a4a0c5cf0c82)))) (q (q (ReplayFast.packedGroup 6 0xb8c1f883a7006a28ac5398ab5148a25dc507831d179e420a01ac035177229dc5248a13202a333a5dcc03505c6162c5b4cffd226900d601e82e307e22da41d38035063b0ec40208d631e3a084c79a824904ce0c741ad4035807a0b8c1f88b69074e48fc84186d900692da62c58f88923b27dc6218a4a8e2321ec06343f187e201e490c8a2a87e31fec1d3d26b19fa39441948b75147d0b8e01e8a29250601e4954403d8bc6078c5538ae314d60b8c01e90e70d021a2456d8711237d0e8e421830f0eae1e8c3f2403d83c600f45358aa7156e162c5718c950d021a24574904d17710b8e0f18a6b15c624741d186810d122b6c57482e31ac646fc3af8bc322e90e8e0f1917885c7078c17141f1874641a20f1c91d0c4a078c1d390d70c8a191c3128dad1d2a2da457283f103e22b847a6881f1a061cb43a08adf23ba2b5429b86fb0d5d07c65588aa10c4a0cd407f89f9139a07c25b4ce95066a1a043448dff17d6366c76683f11e9a1bec3fd8639240a207c3968b6923b9366e34087ef1d622aba5f5c33501fe366c3fd86f717d648126d6c5fd1b593ac65f78a8c9b5b23bc31290090fde191419a86810d1236b47a68d9b0df63ac4766d0e915713ac619a920b0e5a1abc29b91dd219936b66cd86f717d62acc6288a909b37419c55743a79b36247431290d503c617f41d3463d90321fec1de43a7864624740f186450c8e0cd46d68dff074e394455c43a7866a191c3228dad1bfe18f41d38eb1220e2abc37d912c9d63210431c8f4d076e20643378049220e41641858489171e09b21d3c323074e1fd231ec3f1066a36b46ff832301fe394419189f10ff63e7452240ff908218e40e583b90bb61bf40258f51026e04d407f863d01ca0c3c22a8ef29bff327c5548a991bfe46148b086fb0ff63ac26ffca991bfe2a7c3fd86f71d6318e47eb4dff861e21046ff863903960ee42ed86fd0912012c22a8f509bff1a540248eb10dfa2eee1db8bbb194d36b6804910712db29cc5ba8ab888d70c348ed41e3923a18942f1846b0fde1fc44b6898d15962a844a38ab114ca37fc74a8a7b07ca46cc72689bd0b760f341e5849b1cce39ec0f18dac9bff25b45328c9115c925b63f886250d0237fc74a8ecd12da29744938a5b1b5e2982766cecd0fde1a0419a805f1fce189490886fb1f5637ae3f78dea9fcf18948cd4d29907e0edc18b8d4b0ca6068c6944dff8fde18946ff8cd999b229726ffcd630d121a0419a8fe71aca017c6ff8cfd155e2acc55c86fb0ebe311c77d87249bff0cd47f3805f0fde1a243408dff20ee1bec60c91faa0ef433c56c4dff8fde18946ff87ef245642527f3c6890d020cd47f39287246e438a7f3c33500be1bf47f38beb19222baa7f3cadd20ee2b2274ad1731ffe2782645c7eb19161f92235c46b1b372ac4550858b192a2992235c91d066a11ac74a8fe714ba24dc4be8a99155a2ad43c48c950b22163c9238ab922e613dc5578bcf0e5a369c5c88cc70f763e0c2a68d9a9fcf49e488392a91d2b189486b83351d2a0ee441f805f062e1bf46a586530346454274ac33517863a548838ecda34a2ae274aca990ff63f5a64fc011002a4a92235c91d0c4a435448e925f25520c8c9158625066a49fc8838a87156a26fc49b897d155a29cc36c857b0f123f9c64a8c9f07ca3c742c78c1924123b343628e95234e3934330846b005a46aa95cc011002a004c48352b598a22a4a952c01312c5497e48e862521ae497c915833500be1bf4952927ea4bf48ac92f8aa8a50f1bdc95a525f866a017c91bc6fd2549464e4579192a4570cd48ce51db8dfa1f927d8c0c317fa3ec41a751ab90ca21a4427889d017a0d2c1a78387040124760208a6b15c624748d586810d122ba482691bf99222bc28d5c04122f32a9c8738a6aa2d303142d35151837e1222873d107156d424e3a281fd16810b8e535833505c541d6578904d98322b6a376c6ed21cd058600b8160905720ac6a8500d88364032816c3af20e940762c685ec9e9710447a54bdb8c062f6a7e7c83720fa337a792c61116cd39961b580f701ea424a32ccb7b1cc9024604886589b7b36f47924df98dbe3f3a049c0931bf12eee4218bba9fdf05647f74d8f806e363a7efc30b1fbd05868168160991b13746464ed1a37e18e2734c0251da1243600a8e68905720ac826471b8e3e1c6a455c06520390e861d088aa80630cd401848db8d1a236a339c673121944be228922a84531b5c11450a580ca4292685c0651a1544a62cf9128a14f1dc48a8471190761c427fdc395176d3f160448ffa9def14a477b4f3d8b623cf204cc83b01313c0e2528f029e5b0b147964c478ebe1ac2171c5e305c519660d68659188d35060d6865c91b71e3411786c489431e2c57f42e392a626645718aa715a22adc51c8a81213a162c19183e508721fd44de868b0d1a44c47268e7b1cce36b203ec7571df9010603e85fd0ff201020fbc3e503ed010603e82e31ffe4ae402b8c190942429c6a08a6515422b2c55890b1151e2b5446d857b0b161b7c25b83b30081350695c807d05c63ffc02b8c1909421fec7ff90a724f21e2419a80350db24a1c841912f08be1a0425b8c691a8100d63c48a41151a3dcc7de803491b74ae403e82e31ffe429c02b8c190ff6236a250c4a1022a3f147f390cf14ca251c4c68aa1159628cc8588a8f15aa) (q (ReplayFast.packedGroup 6 0x28bc5188a370b1618bc2dd84db09ba247c4d389bd17222ca46e2405b80b6480223ac86d10ca24044278753064e2d5202dc05b14e629ec3378a7f19ea29dc317858b0b76136c26e8474836306c432e4475936624ac4de8b911652309202dccf50cde016c49b89bf12fa2ac45568ab50f1211d47dc87430e8a12dc3698681161d11d6543805b99ea33f402d8acb08ea285c2aa81fb18e5155650b862f1c9a273c4c689470dc20c040fd83870b163adc32c825d0b7602f4061802110be21847678ded091e1a8a23acacb0c5e26344a3824b151e15ec36f84b70b162ff423a405b99fa016c36987892489016e67a8cfd0da61a042c58b5f011e155402d89bd198e2e4426d8b291a531fec5204cfd8cde33d485792b515c133e65f78a9299eb19bc5508a9f154a1b4c3c4922699b30c8421f837b1cc92fae17c87bc977328c47f28a3a92db1474092466f806a19bc41886070c1240d45c5882c91972b343c98fcd151519be3da8cd90ff619bc5728add0d02232a337cbf30f6a19bc4b68beb0b162ee266cc9a7123e28cc5158a29145e28c41588a3a999f0dec5fb8f1906d6463c2dd4bf397da29ca5f5cbed14f52ee63408bb918c637a25dccbed22c50246048865c9317472c1a449718a36453c918496d97da29e2477ca9915422a7c9318a850daa499a465cab9155229543d7c3211ca1022e7ad80111f6e327c00a8013105e4164479808b11960ac2339c51d052601fa337ca710c832fb455443f18082191c32287fb075a210437b881919ea19bc33683f1061e122417687ea87e31ecc2328bea863b010432386450ff627441d688410c4a0c7448683f115422ac456a8ae5149a2b842c587411886207c4fc83e30396122c16f848487e327441f8855da1722aba1f8c3f1230a162c6cd8c1487e345bc52a431d8082191c32287fb075a210418e8aa115623edc2c5864113c20fc218ec0410ff60c74020864513a20eb442086470aba2ae45579059187619061878673256e122a2aec0410c4a15743409066863b1fec54f8a851532189418e43f38bb63d4218eca4309b21b543408933137630545ae859516fa2ca42e0423b94560c7451941898082189486b83a703120fcc11d88ee87e720cc5e5423b8ff61904344823b00820fcc4b6862518a225c43d78a83131629523d7c62516ea1eba4b8c6fb22691ebe346868b125625c44d98a3f14fe1ebc07a884f1d491ebe3f785c30d823faa11dc83d0dee4a7467a823b15d519063fd80410c4a0fcc2ae8a73157229147af89770e5a283c37d8b3e87e7462c92d83b30df640620c4c18914f62dd42fe8ae483130e9c2fe80410c8a191c0c48a7315722abc82c8f5f21721cb439b883d15661e8c23587fb17e6283a0c4c1890d02333a135d15514f106260c480410c4a1fec2ae418995322a7c0c48079154a33e466341898082191c3228c9f14e22aa491091851ebe20f43d1872d08d61fec92d4035806a46ea01ec2131e6a09bc13582dd049100d601e803503123a541d383ad07e62a845588ae5185a208405b83e306b90fce01a803d03123a54020862507e637ac55c43f3807a00d40c483f3008235946b186890fde19043d78ab3103a1cb448791dd24762bf439285151df636d23d7d2ab008235946b191fb1f562074872872d2475190602086251b350fce01e803503120e9c1f986810fde33f42e7c6f717390fce34090d90c822a7a1d3c0410c4a0e9c519418983122ee21f8c3f114c9062602086250b9e435c3fd89d1224201040c48d6513a2358c3d789bf126e25f454c8ab5148a42e4410881d06522abc1f983f50e5a1d1c398886515661fd4717923b03a6023482d47af8082062431292ab0abb162c5f78197982a29020c4d2790ff601040cb86530ad2157441f8d6313a211945f587af15722abc0c48c930fc52fae37b883f075a1f8c3b5928b0ef11ebe0cb80410ca615a42ae883f075a1ebc37b88191a961f8c18a876b1faa177a3d7c7af0b162fac37e9277182a3e2a5f5c1970082194c2b4855d107e0eb440c8d4b0fc60c542ef85471fa9065e41f89d1075a01040d181970ff612141f1882124711ebe4e880410f5e194c3fd80410c4a466c0208cc314860ca454c8beb153e1bdc03e8d291546351c5c485b906e12fae5548cc314860ca454c81891a5228346a386d706e216e436347af953a2a6441f83ad0346065c3fd8489062e283454286dd0f5d27468b98fff1b95173e0208625074f28ac514831d8b16378201ac0410c4a00f42f180350fde173c4c68acb1542251c4e78ab114ca29ec51983a715c23f444de85bb1e2e393424d87fb149a03d44e88ad5063a285c8178ec510aa0f9c43449d18d0e3b3c42a886511220f9c74445cf806a1fbc02086250b9e3362320c6f719e9173e01a86890d021fc43f7803d0b9e19045f58cfd1e3a44343fd831d13a133f65578ac91ffa2a325f5c0410fde18944b68beb14ee2a0c7fe928497d72dd46f546419d56492c51a8f1d1831173e5f58079250625b43fd8681199e1bdc32085cf150519063408ccf0dee1a243f887ef19fa2cfc6b686f70c82255c4ef899d14aa287c6468381195933f639687571ebe2baa667d16515b92fae7559287249500d601a8bb995422ac4532858b0ff60fc660a8a4c874f01e47e84035806a010431290d6806b1fec01a42e3945e3ff45134035807a) (ReplayFast.packedGroup 6 0x278401a83c70736244c1cd8b9b06ca178c1998acd15a6284c36b895a919700bc02d835500f2022c4658a9f15462ffc55448cb805e016c1aa8079011649f402d835500f2022c46583b1005e00d41e385e312ae2b245668bff15a5255e2c589e11736277c959858b12ae42cc4ce8aeb14aa444c6468b551b2616ec38984db0a123c8446f49df9736162c4f08c172566162c54189572166277c4ce8aeb16aa1cec39c85bb1c9a136c79088689197162c1aa805b076201e4017808b13c2244c02d802f01160d5403c83b11736232c2f18035078e016c017808b06aa01e41d883650667305c2c589e1066a4acc2c5895721662674575911316aa26f42dd87150156136c0f08332982f2e6c60b8acd0e6e2b4a60bcb9b0b16278419a92b30b162a0c4ab90b313be2bac8898c8d16aa1cec39c89bd0b76393405584db10d2219443584cb03c230025cdc58b13c24acc56e43dd865a21521aac08b005e016c1aa83dd21ee365440e8a8315ba33b4577435586aa00d402d8413002e182458e82091af50d56045802f00b60d5487b83dd0ff62d7e40e91d687bb46144f083b10b164acc8514355806a016c209808b06aa05647aa85e116b60ad4639882c86ab00d402d8413011600bc1ee87fb21e62d7c0a88d7b04320b0c416880906a92d7e2f083df00ca01846ef87dc87bb00d42098b5f216d022e01a805b07ba022c4c7c2930ca642343d0801302ae0f7c7198f3686ab31244c7408b80b60f7403c802f006a1fec3298c17011605645cd842d010e03f409280d3198e20241aa880d22820c646304cc78ca62e6c043815901fa049406980b71e7201948478783185a2a8454f8a431ee6283265ecae515ba287c7b98a54982f00d402d83dd0ca61fec03c83b12286022c0ac8b9b010e03f41ac8125216e02dc1f18c2d24e92e6e0ac846300220f6c7968efc86b3056404380fd024a0d647aa8d3d197904960ac80b51ae23fba07ec0cf01fa02d2045c03500b60f7432987fb00f200bc3da81250115194e3d182912119049628e805b07ba00d43298087024a34f479b854309d6260a329c01508c648c4031912481170204041807f01150d560ac8f3706aa145405a8d710bed10b66ef821905823d521eec02f006a016c1ee8293085a3fe40f686530ff6091c17482eb1735194e79690b6885b00d402d802f07ba10ac1028209085a305a215c293002e104c7a1903f07be05445838d7b22f6305a1eec03500b61fec61283dd0ca60d6c1b083b3221e0f7c1ed828b0522118c215808700fe1ec4069909100cd194e79b840f0a2a10ac8ec8159085a17dc48791dc87bb00d432982191bbe0b0c16083dc8ca700d41d8820f08564764216917d197a243c32991dd1a7a145479b4cbd82b23fc42fb83d30a2a4562215c42d0a3a41ac8c09175085530962099001184a31ce404835a984b2d7c10c82c322f641125afc20f163904fe106813e805f00d402d8b5f005e1bdc612820d11722cd2612cc11178a2ff2608c061042a2cd25fecf3700ce05442f04bcb9e6e3ce41ae8215221e17825e2c76b2519244e9598ae4805f2d7c01a805b0d7e1fec5e289b5215600bc5388aa51546283455487310db647e2017cbc5136a244c53b8a49087e356c01749b3a3522f044f14913978a26d485589b312252f161d990a9223a36545e28acb159e2b34545868919792f162c58bc515c22b9c34492b2978b18bc65189b896bf00d402d86bf0ff62d7c37b807d0cb21d5c76e86b1041a08542a191251e6e019c8b584631a7a01fc0698fee96bf016c01a89b50ff6244c587912508662c7c5af8379005e2f145388aa5141a3a6c4f7402fa02a00bc4fa4bc58b1626cc95189f896bf3cdc79c835d042a462258fc3b3134d2c3e3b08515230247748ba850f0bee05648ef49b58df63a124d9c58b0c5e310c62889ec934f3cdc79c835d042a0364033491394862934524858b0c5e2fbc52046bf9796104c26e87fb104a181c3048b1d1f7e35ec79c81591eaa204c5c0828323061ada26ec75f1f7e023e35a808d0d61016e0478a2b14e6016c23bcbed1571016e047805b153228ac5398ab112fa26fc49b8035078e4a1c35f84dd087e0c841bd847715661a244d18029178e3c6475d823304622154456886904fa390a23bc75f08ee20a458e828b07bb43e48bd85f507b913760478dda845b1b64761408f80b613740478a3314f62b2c116878197da2b92116d28715c223043178e4d139e26344a3858b087e0c841bd8bf71e320dac2dd8f171d7603d44348781045a21542478c3c8f03251c4c68bc50cb51d161928daa811f00d402d808f0d7e13743a28a830d2a26d47d5474589ba016c04787450b162fb42e78e608e8b00d402d808f0d7e1e0c3c086f7222634fc32c87571c311afe3c192871b2a1d7c39187250a6e0a2c1498b1e8c832f4c14b408f89ba023c53b858b23850b8e5f78a6e811f13742c582e30c82023c36c8a8b09ba190404786d91a52162c190837b0c5e303c35f85ba811f137404789c7127e19bc2c58a8b1bba33646f4466f89b6244a047c4dd24e61fec26e8a410b162dec1908d09011e18bc21f8cce8cb31bdc34d464189ba162c171805b09ba162c3209287215e33e2320c58b17da428a26ec05b15424a9c26e4555941a0e1c5218d47182113765148a71154a4a1c320405b8cde016c5198a2b1452))) (q (q (ReplayFast.packedGroup 6 0x2f744c1856709d5252601785fd010e055c2fb85fb19b63cc429b81950cee24cc48a8db1127345ec1458f2d07bd24ce35982c30d5d24565728add1f7a13e627c8ae4921f241c0ab8ff123e201fa483c085010e25b247bcae5244a29b2465c90711e2242447b842d12b921ce4a5899113a621ca444cc4f121108fe186823f04d91d6e1158a088d7f38dc530466996e60f7a2e9cae514762a0c50f8fa914a913de3f687e305c20c62230ca8d151e49945058f73148110c636e8bf8885b1b74627442b9552280451d8add143e3b5c54b43a195522b7454b84b718a50d6639b8a3486af0c842e943558ef21aba199c36b194a24e201ec6fb076200f2017c7f9005d0b4e6e98ae1142e1b9454741b79f9217da092c37b0702280a07ec37b180501e6565925d15c101661628430806b15ec5e8402f80b22ac454c802f006a01e4557812517862ae41698a2b01fa34144c781b7085a259c6ef82190eba2c4207ec0fd15650b4e02c802f024a2ac403c8aaf0d022a643fd8a45064206dc50781fb0dae0df40eb412580b201e45578aad005e2ad485c8da7150d01e602c802f006a45cc03c8d05080e0eb41068215024a1bdc3fd883f225e0b4c2f08bfd02b21dac4b384c10d5d0b4e10a820d00fa19643ab905906aa0d6403f412580b200bc01a807922e62ae42308cd3141e1fec5878a45224a2c7c21989f1070a0cca03cc059005e2ac401a80790ff604941ab8a0f05a61b7454342d3a4de2ac203cd17315722ad403c8ca3156501e68b98ab9161e1434229845120b2146c40e872d121e45da02dcddf07b1016602c802f075a00d4203835d016e016c6168aa080b701640178035080e341402d8079169a2a7c5068ddf0d020f6422782d3148501e602c8079005d025e34086d524f5016602d802f00b22f0c3fd8097154228cc56a8ae5149a162c3ad40978ff6016c0178035012e2d3454f8a0d14861a04169ce071509025e3fd805b0b16025c5178ac91e3629220dbcbc3107e0c5c37e82d2812f01643fd805b005e2f0c0db80970c5e31443da89b7125e0ac204bc943131228c44a48a4a80b3016c017805913a2461403cc3ad0d7e00d202cc05b00f2016487b881d0855016603c805b00b22b2c5648acf012e37e45454059805e00d441a84f7163a0afc83f807900b601645508b4d153e2a945518d470da62fe202cc02f006a20d427b8b1d057e41fc03c858b0c5e232c1dc896f07720edc317858b111201641d089b30cd1232e41a840d0916069c444c62f0cb901e602d802f1ffe17148c2842b0ff6162c03c8a3315aa29343adc3211db501e68b7807915b2275c4a782b080f318bc6608943131201e4518442b80b606dc8c2405b805e00d48b9805b1a0a101c1d6820d042a10ac37b87fb107e44bc3ad85e117fa05643b58bdf0d5e1f8c26080830f651d6e10a820d00fa19643ab84ab06aa30f44b18359193d10ae017805b075a00d4203835d1a0a0854215911d005e00d402d83ad0d7f101c26ecc4906b910ae587918880b700bc02d87fb22e604941ab842b154228a45518a0d1486351c190837d16aa338c5c4442b836e1bdc7d54357805e20fc37b9173122906de2c590a2824b1bdc03e875704a620fc37b83170117382c3f6405b80b600bc8b98035024a022c5a68aa51546283436d8bf90ff6351a092cae115be328c572408b805e45cc02d808b145e2b346f4858b23f9022e2c586950c5e2dec1f68bef152e20846c88c2d067a36ba02dc035005e1fec02d8aa1126626ec5a68a29154a28345218d470f120df436d832106d211342258f85044a4634364405b8ff61a5402d8947131a2b2c5198a4d216201e61908dae80b700d40178b0f206e414401a802f08a2114c21980790b161fec02d8a2f127e26144e38a49142620bc190837d0a9232b202dc02f08ce016c317858b1ffa2dec61689bd103a289c54980c501861d240db407980b61bec7d5405b8b1600bc8b991b6805f00bc5588a9901162acc03c8ab900b62abc07ec7370855016e0178a9900f22ae40458ab315621a24539897d137e24dc02d87fb148a00a440e88211ed21cf439f83e310d2219458d8a0f045640bc5c488551c5e123c2d14079805e2ac40458ab30d1200d402d807908261afc55a8aaf179e1cbc07e91e7194242da07ec72f08261a241cd8ca106b5022e0178a7315622a644be89bf126e016c01a808b157203f455790b90d02263c3fd8a45024a283c36b8973070208ac60e8c0f1ed21fcc1ab8868824b29145588aaf15321c1c4be89bf126e0f1c1d89143024a10ae6688a8686af1fd41ab85a2824b1a043a5874d005220847b483e310d22194772835b115202dc0f781250b561fd41abc4b11e410496444843f0fe6163c42a823106e2303c0f28383050201c407d40fd805e00d402d808b14e61fec4da8a45141e0e0421f83330dee01f432c8757131e194c60886b120b2055c1aa896706b203f41ab812486ab13048b5912486672ac41158ab50f121b6c64d8368811701e426e8c2509ba01e4215402f80b600bc045835500f2232c1998aa1153e2a8c5548a0d0dae47941cd895a8667232c017805b06aa01e43da808b006a0f1c2f1833313be1d6c56a8bff15bd1d6e4ef875b12ae0ecc4ce881d0e6e252c4e982b093bf444c65e499d94964264489c9cd13ed0cce02d835500f2022c2c588cb005e) (ReplayFast.packedGroup 6 0x2ce02c8095005e20f405987fb08d6118c04381570efe1ecc483898f00fe17ec66d8f3722811dfe82f85831e6e0f7c7f182b919b511ae0178095107a02cc94e87fb00b200f47958ff1083211ac18f895d1a921e847048cdb01c6342a235c5410fca3cdc892877f1c120b0c6bd40b380b200f404a802f1e5620f4235863d0ff602cc231808702ae17dc66d867520be2f543d98721057a0f7a485ca7b14e629bc7e68a78920b2ae45728add1f9a2a5a444c8fd1cee452495c8c9f1dae26a2235c059009602540178f2b007a20f42ed87fb074202cc23180870382067c09785fb0bfe336c0728c2f189a4502059c0b30833106418c40b39fe202cc3c1831f06ae352466d8f2d209d0d5e73b91491bea3eda18fc087121e1eca059d05f0a821f942c08f3102ae054473b8015002645247db89ad1a761b5c4444059812a00bc41e86fd1a5a012405986250c8a191c183830d00b20ec440c826d0cda0bac3f54059812a00bc795883d0ff61bf469680b30c4a19143238307061a012401e80590866372423587eb0e5a15b418f8a7115522c0c514431f837a44541ab831f14f629bc7f68a78863f27345f689e480b33cac41e8058843b0b0c10e4059861a1bf418f846b0a8201645fd83e105223822059c02f012a20f437e8d2d009202cc1868905076224341374905812a02cc1868085005e20f437e8d2d00921fec4828dc9211211ac13482c319b5241604a80b3005e20f437e8d2d00923cac18686fd063e11ac2a08f3100b30544033805912150c7e042808905ce39141f083d904d2054418f40b3805e025441e86fd1a5a1fec79580b30762206448284631fe2335c486c20f19b524160438cdb0cea0c4c5ea40b3805e025441e86fd1a5a1fec79580b308c624142ff8cdb0626352415c84f580b20f62059c095005e021c05987b302ae1bf4795883d0bfe336c18987e5057201641ef40b3805e02548f480b2837b29145218a4d1482292c26c84b70daa13d2059c02f012a02cc2198157010e20f437e8d2d00921fec01e8f2b19b60c4c1458bd50fca0f7c33a8783058220641348379044206f488a914d06ae162c84b890c929f3c6c514435794e628ac1ab89f0921b27945138df3146506f65228a43149a2904525929b09b21b5467240b382ae20f437e8d2d0ff63cac7f8810f034a06f45fd403d805e025441e86f70ff602cc3228647007a253c4ae890d12ae372416f82e517321f943b68ff692af255c0a8910f0ef2342c033858317422e624abc3db07c23cdc16d8b98921b191c37b883d0c7a19b44868dc905be1faa4a7c03d005e02cc32386450c4a1fec04a86f7107a4a74183890d1b920b7c33387ea921b3cac4868151166a0c7c7d0490d8bfe2fea01ec095005e1fec059883d0dee34b4024803d0c8e191448643d58eae3b72059c7fb012a1bdc017883d07aa02cc04484630bfe336c3bc8d4908330acc91640b3805e02541ea84190ff6255c05985fb0bfe336c617894e92bb416495c8c9f1f6e26b476c88fc816702cc37b8f2b107a241431e922902a21de459a831f12f60f6433a90608167012c37b8f2b107a176c94e922902a202cc6888b35025e0c7c4bd83d91b92118c16f867b0fd5255e01786f7107a34b4024803d121b24141868b990bfe0c3437b877900ce11ac1088e4504d124167da9059135a23f43eacf631351106632c875722e216221eac6f7005e055c9144307993e416495c8c511f6d0256017809503c606241d387fb060e0c744e88a6314d233045364307805e078c0c483a7075a210402086470c8a189449c80491f5a00f4169929f060e36545cb858b1372467c621896f189e278a183c30707aa106416f90f10916072471a4419890a120c0e482e105b638d439243d588ca1ec46a98482860f411c20c85150ec2401204ac02f012a191432383d510821fec33585fb0bfa17fc66d8307121a004482c8c9f1f6e26b4482893912ce253c2c5895c860f0c1c3ea49398c720ee40e585db1ea21bec02543f38772072c1f9491582f2122a38dc84107724a221eac02f012a191c32285f30bfa0f54486891510420f8c33443d5805e17f466d80950bfe17ec2f885f30c8e19142b383d512ae3cdc33480108acf0a2c71a8728812b00bc2fe8567012a0c6e87b881d122902562b3802f0e3617f43fd85fb19b6259c025831b1272259c3fd809492cf0edc37d8311042218e4024826e8a7724cc357853b00cd24e61d68fad17950256854809521b6207465191291545025649c895d15622a8450b8a33151e27e404a80c301e2257e021811c92bb365416990e112ba2a6486c8baf150925761908b5515662a4476c89fa927329145268a5114823c1c52745678e3600bc2fe8939122a17ec66d90370ace324c8bd456799b64504683856692b70c847ce494993fa33044fb4939805e1c6c482cb0f0bfe336c71a828b22f643e42fa8e4a8e3700bc2fe89490ff6241448a8db10bf6336c145895b1b92118c8bd89390e362f724add0511e623cb42fa8728920b1fec4a4802f0bfa24144ad801902b23fc42fb84630bf60224290495b805e17f44a487fb120a255e01785fb0bfe336c1ea894f842a1f72482c02f120a118c878876319b52416587802f1fe24144892894f120a47c40a88e35063e36d2482c90512b22fb44af494f8a3a336c79690f88acf476428e85fb099a)) (q (ReplayFast.packedGroup 6 0x1fbc3f985970f161b1c591843d164d1aa6189820f04dd19f602482688ceb012c096436384161ac20dbc0dd06c505560aa81b68ce31b7c56d466d95de287c6208a828ca71aa404646459e1e0232320c1bf182515b65748adb0e6e2bc22aac1b308dd14368a5840f056a0f7a0e7cf5102fa073a27ac6811c0d133606885b288d70ec472c411d816e0472230ce0709b21fbc673442b9666383410b8065098d01060208a70883344ac0e743f19bbe0f7a1d3ca83087e29521d0c64107c10d5e3fb80b2863f12dc18eca8717e227b2147c28b0eba1c92146c28707bd094e3c38f4083c728c41908a4a837b40dc2424189a4ca2a3a087c83d0dfa34b207fd15521f902ce3fc802e812b2524500405b8d121c5202ccae51506295451d8a1f024a00f2020ca73242628fa01ec321164100be0178095007a078c0208189074e18941f8831d21ad00f60178095107a00f402d8d05080e0eb41ae80b3089e03fc0878049221e0f7c6ef86fd00b1043e31c871b0dfa012a07fd2af1a0902ce2038b05090a072c887405b807a02540178f2b016610cc229844f08a2016c10f804b07421064444825301fe1e848f4846081ff03941468fd9063e2acc5278d4513f5016e017883d0dee24e4024805901fe016c0de8d4881ff327c47e9059257226a44d68e7701e2030c1bf895e816702540178f2b007a043c044808501fe02cc10f842b0ff6094c14787830f460a34072cbbd01ca2a32147c095007a043c059802f043e022404280ff1e561fec129842b051e0d5a18fd0bb0f26266a146c46b13c2430c5578baf15a902ce187802f107a1bdc0598b9905ce488a129ca4314520c84266410f812a00bc795810f007a094c10f87fb00961064146831f11121e841d0878313c213a45de922706af27842748bbd06ad13a65578a8d15aa292c7038a14860f24d456b4253805e20f43fd86f70c72012402c82530f66016c5cc8d49206e347c3bc410f812a00bc795803d0166087c02587fb060e10641468ff1021e33fc44484611c1213a42fd9222899b2a646038aa088d749b454744618b02457c66d44199da2191c1f943078bf61432146c6450c8e222210fc83d0dfa2eec6968048816700bc41e87fb0dee18e402480590166160c81b81bd1f42378a0dec76d19b502ce3f5805b862a336a02cc83d076e19f4653403d805e016c059803d05ce0bb41ec85fb1e6d00f60178095107a00f402c80b30ff6016c0de82df05ca087c3688653051a160c3eb8f371fee427c0f789e121ea11845a188ee851b0254017805b016600f402c883d0ff606f417282df043e194c36890610e5a43d4230911911dd087e2a087e51e6e3fdc7aa80610fc106f6017821f1e6e160c0de421f87b60f640a881591bbe35ea072d29115a902ce02d8059012a00bc795803d01661e8c4f087fb07421184477828d177a1ebc52540b380b6016404a802f1e5600f4059830708b20b7c17482e507420394368821f08d61c941abc28d08c1087e368808909d61cb440f83e321fa3d5410f8461218623ba10fc5fb099a087a072c02f1e560e84025883d0fd61f94338866d0e5a18f40728cf71ea90c1e059802f0cce0c1a072cb2b025e3444072817f0cd10c1e02d8059012a00bc795803d107a0c1c3688357051f0a441478724860f1fac3f182db051e382427a428f9a7605441f040b380b6016404a802f1e5600f441e80b30da20c1c22c82e50742106487f87d7121a02242758085051e260c0408c4d1ea911ae5508a710aaa28a220cc45920c247a4486430781661b4402d808909d6016404a802f1e5600f47f881bd21fe0c1c1abc7fb121a0e82146d0c3218d06f641e8cdb05060c243f48f2d07b102ce02d8059009602540178f2b007a20f43fd83a1016615b41ab82df0fca06f48f4846111de27843d78bbd1215087e042808913061d74040821f05190d5e01780b30ff60214795883d1fe2044c2ff867b0cea0394097863c860f36144c18080816720f43f5830919b5016e02c803d012a00bc795830701660d5c3fd841908d6118c7f885fb0bfe3cdc02d87dc88d71f14046808709d61ecc4c785fb13063cdc03f914119b510660178095007a01641ab87fb060e02cc36884190b061604235846300220054009905925723edc89290c5121111ae79b815707be17fc66d8ddf051630bc6bd44199e5620f43bf846b08c63fc420c87e90bf617fc66d87e185861f72235c83d010e11ac0ca867f0bf617fc66d85db102e30bc3ee820924691dfe4c785fb23d23cdc89287e922e2118c18c914100fd0d5e0178095060e02cc41e83570efe1f3c3fd8463032a202c33f477f86ae00bc04a803d00b20c1c05987fb08c6055c0ca87e10efe336c15e82b307bd1f8602c803d012a00bc795830701661fec1d086d10fae336c7fa890c8f5f2abc3d78a308eff1b44017883d0cfe1fa42ed872d23d2118447790f519a2266a1abc02f012a3cac01e8059060e02cc368877f0f060c7c3fd83a106ae1e84486477f805e0254795803d00b20c1c05986d10ff61dfc20c87e092af0acc1ec490d88c223bc87a890b896e43223f0c02f0fc215b42c0914920b24ae464f8fb7096e394a3f0c3a1005e20f43f4872d23d2118447792710fc2430c85d47e190420fec48544e99a662cb400d801309d21f823bfc02f08d7055c2fd8f30860f18943228647060d) (ReplayFast.packedGroup 6 0x184c69c48138fea1a0440b42b9923a2aba095c08702be4a3a071c4130572038c00b8019102604ac06b835d1dca205403284c90b65153e04484628257204c15c88ef106a20cc09589b9016e1fec3fc854f1155204e47780e30032005c15c88331026301c4d6875f100a16243574c078572104c07180b11ec926b620989ad0bc126e647780e3002e0ae441984131dca26b603280610c3522ae6c48cc69027038c2098c7f042a33822a7cc2d1536290c687892481c70ae40958413104a23bc2a780e319c20ad463940e3937207a415a80e303023d92071c0e300ce0d74772854310261aba15cc8ab057223be30183569157104c416854712b2005c4778d3900ce2d6c05888aa91df01840c08ee48573104c416854712b2153c15c8ce100ce26e40c081e91dc904ae20983b31c260d6c1ae835701b2033c4d482b500ce04ac2a3882c8257104c1d9835d1c2620cc3fc80b711de104c1d98e1306ae20cc3fc8cd71b1204aa4d4c413135104ae20983b306ba02dc41888330cb6169c09549a9a0723d0a4b1cddf06b52566209882d16ae2dc43ba8177117208342f04909950e27b46218a4091fb1cf440e48f38f5e168a478c22b1f5d0bce3af82f291d71d9c20a482f802239d201cc6db11e100563f88c6880271bec3af8c07183100463fb92b91f6e00e441787f920b2004c008801511e625142fc88ea91e73edc3fc90590026004400a89630166162c75c8db280734ae43fc90590026004400a8039003a1fdc6bd8fb691e308ac65748cb87021f561158f9f18d100e695c89090ff6005400980110072232c3fc87d511fa17644ac88f1021e23ca4acc7f920b21fdc7db84d90ff626b44848fb51bee08ac1c08f9e8fab1fdc7db87f920b21fec4d687d508c239da3eac6fd119624247da87fb135a355c417883d0baa20641d887d491e70eec0e748cb802600540088963119623cc25b8e0f06ae23aa465c7f70dee25644d48e851b3a19643fd8015002600444654d9d8026005400889630fee02cc6d98b7f8b1a315a4acc013002a00444b187f7016636cc2c686f716fe25643b48d9b8b4612ac3574b7f802a1fec4d686f712123ed41fd9297166524266ce80150026004401c8b6b1cee1fec4d687f712121bdc95c88f316fe1fe482c4b7f9f6e1b441158b7e92131fdc7db87f920b24ae448483151b3640940594d9ba57225146d949099b3a0054009801100722dac3fc9059107e1fdc7db8e770ff626b436e84d904562df462786c9229224243c187570fc92dae37e8b6a9b230dec7b64d4f80c20a2c8054b299072353a48dc5951235257e4af826e8d8f03d459486c90d8e1e3471c4b15870e0c040fd843f0642303c23682230fea0fdc1fc8eb7069a1a1458a4d7d8182169a5fec41d0ed23c225fdc54306c222e42d8861a8cef1fe43fd863903963b441f980870ced234e79681830d6a150c2528067056e1ca23a7cf2d0d6900162c68821103a168c157816f0a62219442d80551102234c481874f000a031c19e8bfb17fa1fd2002c005014a3b6c25e474f8b1a168c29884b7095a1d3c5fd80c7014a028c3fa870b20392fee2d18531115e2fec4274d7b8f121b649404d6d928a291a6b2c1a10269358e2a1861e926b0fa449a4d578c5e345e68b8cb2874b0e945304d539062104c4168b8b1172352e0bb83f09a7f18dc7024d3d87be0f640cd8dc89a5310cc1ec8cfc99ff343c4928a9a99af335c5d08a9899fb35b489d4cf99afa295267acabd158e1cdc5604cf19aae2aaa677c68319db12dc371869e99c712dc83c4cdb948e10fc53a4cd7974233c2663c9f1155a31b45394cbd81120c6226bc22b09ae1e2c3644ca197a63eec1ed4c9f945e29dc5248c61887e03f2629d17f00cd13362ec84cc8e871d0c7ba47678ece337a617c22b1f09309610a8066982f134c26b8b0098270c8459e4c0790661056416841519bd300e42783f910c92ff6767868f0e9d2fee4cf83251d7a1d3a5efce1317ab3cb48214bd194ba28f45118d2113d12f2e6608ac2977b2bb4571889515d12eee2d38ba18b1a162c5554b9ba08e41cc0334b978032044a2afc55f0ad219fa586c0a502de2c325b9c3ad1b012cde06f83b30bb2408c09b4b2d86320b6c16f83d89657022c04482e11c161f8a045cd4901152c9e20e8835105910f636c843c803f075416682a5046e007c1814b239c6a1ad410a820d200a2c6e29c8066961f180c3068a5f0c56298254ec3a92031284e49c8aa694030e0c4ff49df8dde2cfa4ebc2111669274639e873f10d1242600a8011002624220dcc1b908e501de45688df00ed26ee0df920c937322e46bd43a5874a2ab24d9c76d0fcd267625585ac8d7f1afc565498b9316168a4cdc78d12cd257e0f38248927b21a4432885512be03d449e4991856a0a5a4b6c213075e0d6a4b3c2331eed257e438884f01ea37924aec0b700b9252657686718ce22a5249cca95096e2b6a464cb350c63084403343e78c6223221e4c3e708da0a7c1e4493587ce219a1a9c75f06a6311a0bdc483091240dc82382c502f610ba095c12b1549243654c8aa5150a3b04550490b95962a745458c51155923be54e8c2d1559222618a87e4902f117c53147e19e5a406a3eec20d0d691f5e4ec8b371ded1ebe296865a8eff29645318fcd14b91c6e10a8e3e89a31fcc1e6443d89b203c467384d119de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb865268f8b149104265328a5919a2296a01dc10900750b760fd86a0857304a45c581810ee2338458e88170eb22f64796872d0fee1fec3fc8d8919ae0a6441882e10fd604a43b88ce1163a1fe440b875917b21fec3fb8b8b02fa05dc796876f0e5a0b743fc8cd70fee27843fd82b90f6619a47c442dd99ae205c4f082dc85c304a43b88ce1163a1fe466b88170eb22f646c487f713c21fec5c5818102fa05dc796876f0e5a20c42c2829905720b7611d8f8885731fe466b87f713c21fec15c848b05b90ae63fb87f924e2335c4f087fb05720ee416ec21d1e623e2215cc3790ff21fec3fb8d0f077a0c1c243915b07be09c415c8de513f10ae63c9805a8533038c3ef835d02564a7c15c89e719a2242212fc7f714660c84460412b87620d72094c7f7106220b40c182dd00ca14e414c86110c0e185429f87e305c219f459380e309ee0ec440c812b0832074404381290f661aac1af412b8ff6038c30a87f90c0e335c3088d890fee205c095894715422ac44608ad514ca2afc70285bd01ea323c2f38d97182904ae07188310c0e185466b8817025632bc6648aae82570ec407186150c0e335c3088d890a7220b40c185bd17de16ec07384cf1b5204ac05b8c2d150904ae170835f0d56081412f87b300fe04b4095467d90621fe466b83e3102e19f46a883170ff631943fc87f713ba28cc5508ab111822b544e7898d142e0df44c58c2c93bb1fec7448a31142a27745314e898ff6319466448138cea177a33ec18309ee08ec21342dd8ff21fec3fb8831105a060c40b806718722d9c81a82b705820af43f28d491d1218342fe8cd705ba19f44094cb9956218dc55f44d589aa2af2409cc6510263c9a33ec10f0cf90b7616e82490f66006c65c4e89906238aa40bc7690dee20c440b42dd85d60b743f24e85882601741ef80b102e626a273bc1cb1086122a73aca190e6e285272bc4c30d6937b62a38f2d1bd9255e24089571ac3026c16d83d898070c3c840495596860d161a285a886a335844aa8c0306a10d4e73e835317f5394e1d791169bfb0e145904ce9884a33a2696c43f14492cae4198d2c8c4f189c62849658036259248ac6af0982019a413c21313be2dc441391168fb310745c587d9122a0d7218ccdfd1059022e0458b2b06312c8e06c839906b9002e4ac875f16ae002c0c18b228c27184c41640d381a601fa71fc775197538e6887835c9c6f1b947634e338dca310270ccc2506b51f7e1d987de9bc71d5c6f14e15890a122c16f809a8f9714e42a182f2823f1abc35886ab12f63c0c2b287248197047c09080a101951f1e3d087a3105d1e2e369878b20da1eea3e2c6810d0e08da2a7c9fd14a22c2455a421d810e153a0cdc7570eb21cb43c187a30e3a1e843cf87c50f8e1f2c417819b032a3cb470a8c9315ba2b947198a3b1c6e11741ea8249043a2ce450f82671c322bc271bca3b15ca2b740ca848b1672287c1db8af09c671a0452a83df08ba2db47b88a1e9c330eec33e4e1599261fec5784e098e4a15943944e018a8616ca6fcc615206904ce2ec83b301ba04ca6facad9151a2b547838ad69b3f37e455e4b5395262a5c6608a8c96a30f7c1ec819b08c508ee6fa87f90476149e3fb890a847738241ab861901c62d446fa87f919ae1fec1e387f7047629cc5378a75128a29ea11dc23b1f16230211dc23b15123804555423b84a2179c8cc8e4d0cb61974293823b087e0c841bd8c6116a63aec72b8d9e9c130d5c6fa87f919ae1fdc8cd4cb5a32630b43968cb5131533a6674882c9bff335c3fa4df586ae1fe46c44b5186ae18641db840d1aa220d42a387f70c3605f424582f1062e37d45a88abb15861e241168a8896a30d5c30c80e3169a20d43fb8d510a8e1034824844f076e186c0be848b062e37d42c68b51145e292419087f516aa1a045668b5715912d465a683570c3220d43fb8d510a8e1034824844f076e186c0be848b062e37d43fc8d890b1a038c8f98b511826289c6288a2a96a320d4340868924222d5c5a88951152137d65658abf15c218ac92e4ded87b642f46f5c17700cd035606a807e9bd340dc1ed4de597e22a826f0c40d07b12eee1908fa28ce718d475340ff87f603fa0e6ccd71776466a05dd12b039900362c68c310b463abc06080bb00190f5614983de80fb01f43ab83d5051e1c8c392882f211e19cc58e81811fdd2bee3458e148993132457d807e9bb71ac43578215098a019a6e5c62b15153726564862b1579371622983d88f571ea43d5882e85cb400c1728dc188a620ba6d9cac70c6e2ae23bdcdc11b8a1dec6d98b069b8b107441c8b8b02fa2db23bdc82507523714109877a9b8b10747c84dc1883a0ea44128dc1176e0d6c0698213160e2e2c3bd4dc1883a0ea41ae808120a936d63c38aec8103151c354407f80fe0202354c3a91b02411c629408380921aa2040c083010220ba584c637161136ce0318c3923dd36b681b8453090d257e37e85d90ff601244af826c8f4f1e9c3d2882e9b4f20ec5b384849b3b299453d8a4d228a27e2687c9f1141e2a1c54c8ed7155d0e6e4108af085730e6c15c4caf94ba0ca45224c7f8ed22eca120c1e7048131ce0fa80031ac20d240b78dc0980f1fbc40e870b0bcd2e0e1da8b8293731054309c61316e126b61d688411031247694e80dd23a6401a455c75f102f1abc2a18b6e902b) (q (ReplayFast.packedGroup 6 0x176400b8019099a3e5c1098543099104ce06e83b300962cdc09987f904ca1314709929506bd04ce09983b30bb232640c984cd20e2044a02bc951158500762ec87f7077225d400e870100ae036c0e281370306098c402848a803b25d457787f715c22b643408a930daa176431c87f9159e1fec55a8baf14a21f7c3c1894f099a16cc00e80dd1e3628da00ec593158640948d7801d19261aea4a7ce97129d25d63fb8ae115b21a0454986d5106a1fe46db92071569015e3fb87010772176402b80dd1c022e6a02bca3712f21fe402b8ab48c8b373456140578fee2b8456c868115261b544ba8baf1e361e0c2c98ac30c8a1804812899717ba46bc02b85f500fe40dc146498b811a345478746458032191426649759b622bba4a7cd151e1e1c8a4a5c3210d020df436b8e1c92271a046e6832b065a0dbc9178b7c90e70e041908ec890c72b8452891f7164120c66fc88178c2e34e2212c42506b90c6e1fd834883131fe493486b92176062436a831a8fd71bf41db8ca7107e0c5c4af808919150c6e3fb818911de42ec889831b0dfa27841ab87930f361e744e9894b102e3f643f589fb0bb23e3453e87fb149e480c190837b1696399240bc7930f060c6c1ab881313f61bf43fd8a4f1aae29f4354883f062e1502409c3b101ba444462d835e8fd7136431782d7138230842e080ef10e51f7e87b89e11b2a2d4c5d78c0515c10c6e3fb87f911de0c6a3ecc81d21511f562fc835681ff03fc40f41558f4e1b3a070c1550bee446c07041558032021c0aa46f18916120c0ca8eee88ff0ec457c43e199c21dd479443bd906626e2174c2e9048d0e1e32b805f236a29646548a5e860f1ae45128a031cc21f52135c26b15050b864f28f4d13d10a6659e89f283c7052c1f04129954227e45898a328123141481940218ff6078c01081290dfa205c02580910ff2099414c86f10fbe1fac18386371225042631b8a108043042401081290dfa205c54f8a85141a290c3408e071ce1078e084802102521bf440b87f917ca2a7c5428a0d148613d454c4109804204a43788aa117ca1fe401081290de22a8404887eb0dfa012c40b826519720a62048c10902521bc44188091004240f45504109812220c481e809101c6008409486fd141a290c4f78a5b1a8e0e146618d868123008423f81290de2024408487df1542253c521410988fe1fac09486f103c628cc52687f91972042215ccdf313c509767038a2a83c702443408c6508fe1fd2048c1290de21bf440b8a15151a2b5452589f70ff21184557402188fe04a4378881700421fec04881e31e56027415c41e3812204a437887fb08fe1fac0f187f91b120b840848c3f144d078e04887fb0fd6205c6e481e2812304a401088310fb100863f5881314de2a2401089ed01222a2c6e58c6c812304a437e8813141629bc01089ed071a1bc45478f2b14b246f43fd8df11481008609488130dfa205c0108f2b1f9e0ef2010c11502521fac4098a890de22a3c40b8a8d14de26dc37e8a0b125e11fc36887b51516372c0488d53144e1fe40fd8a870b46323472684b9004215f47e34021870e2394474886710c60bec010825c812329bc5458a8f151a1a04505892f14b21fe454387f50cb608a4198832f0121204e23f87eb02521bc44098975157e1fe47e78aab1ffa2aea4bac59f191e205c3f581290de21fe426a920e90271fec3f581290de21bf440b829912261fe46c48f2b0c6e204a489ca11148e2afc53a8fa914591f661d6841d0fb220b2484c385136111fe3f5847f0ff2335a23fc7fb08fd20ae5588bf9156511fe5f287df0fd604a437886fd025a1fe4183ca73148a283c558897714b904b63f78593151228445238e07157d04ae5228593148d042609486f106420a6440b8831021236dc6e7410982521bc41908299102e042404e8dce8213205c09486f103c60c8414c890902561bf4096810882571114095412d864204b45068dd9154104b619086968213205c09486fd0de21fac0f183210532242441588310212373c18c853f060e1114096837d1416334450b412d96520c8409486fd00961bc46c1836b17e230b407380b724a20ee4096847f037e1f1c882490982521bc440b8d5110571d646e741e38532205c51881e31496205c09486f115aa1bf450a837d04560da421984451056298a14cc7f902521bc437e89090fbe44d448487df02521bc437e88170532298c22f8ad4853324243ef81290dfa0a6448487df02521bc437e88171e4e24243ef81290dfa244c51f8a21140a362c51e491382521bf43f584d90d0237dc5088ccd1405242609486f10fd6335c8cd883102521fac66b86f10dfa1b4440b890912ea2a345138a87141626dc5378a41151e0c841be8bc71969242609486f1102e48443f58ce290270a6455743bd877a2a323f5c1290de2180c05947df906237e45f1467d955e244c5254419810e02143d943bd944e29645058d8b14dd0a665158a0f14ba362c53940b5816a01fa095ca2314c63c6c532412982522e2c0c0877119c22c7440b875917b23cb43fc82990ff608ec66b88170fee04ac15cc9e11f110a6640b81290eb21dc45ec8b1d0ff236246708cd705722e2c0c0817d02ee3cb439688310fee1fec14c83bd13c237fa1decc65165a19a41ed83df08f2114c14b8819002e044c409430794522a8454f8b391419) (ReplayFast.packedGroup 6 0x1dfc53486db147a08ac52c87f914ba1e248f0477f8efe288c5328383140e28f43fc8a5d14b204cc23089e88eff1dfc37b8a650706281c51e822b0fbe1fe452e892713d2118452c49278bb23e323efca3d14ae33f478c4383929e1fec1c183b118ca0eec4f483b714ae32cc51e43838ff628f45328a5912f21fe452e8383107e20f452b8a611aae3ff44f485931252297a1c1c7f914ba25e452c8a650ff628f449389af14d21f7c53088411266295c1c189e88fbf16d453487df14c925e63bf87fb147a1bec53288190ff226d42ea85d914ba29844f480491aae2f4452b82210fbe2dac534497597aa205a4b7c5d5194e012c1f9477f8ff628f43fc8a5d0efe25bc4ba8a610baa20f44bc86fd194e043c40c8a5713d20ec47b18a2292f3281c5328a630ff628f43fc8a5d0d02381c52c497594b21fe452e862f0ff628f45328a630d02249c4d786d509b22d742e0811724ad1dfe3bf8a6492df1fe453280b314b6297c52e8ebf14b1253e3fc8a5c8fbf195c3ef477f94d21e243fc877e926729940878a690f1224cc5368b2b0ff21bec3bf49339036043c5368a5721d626d494c492994ca02cc494893311de467453649338bb223bc6538a6d14d243ac37d87f90c721f7a494c81301651b063f886c106d9075e0fa81d7133d23de0e5839f0911233e25e88cf0af91e2e3b48e3d0422337a38ec6351eb100160028c308d8f0c9c05e834c83af1fbc3f981d68c33229411b41499c6a376a01dc03b029202d22dfc4ed0b4510f607b86c687070e0c21e42b199820ac22c3cb7b1ad515ae2da893288571a043c543a780462c321c3c62f0b8105761b28dfa82b31b4c84940d78da6266a03fc0d700fd05360a6807e8293052403f415382a601fa086c10d00fd0336066807e81a3034403f40cf819e01fa089c15900fd02c6058807e813f027c03f40198032057200bc01702250b865728ac715522ae431b90e885bf3afc4f942db8f120b620ddc7f90ef61d7c396881d125105c65618abf151235ec5554059803a27f2008c7fb00221d7c16f8c9314762b9452a83a7143d004602c875f0ef60b7c3b18e350ec21d5c21985bf11ee0b841c390371a0e3584706842b0a6e128c00882db10121202008c5870e5a05c40dd8e4b05221c74008856b0c4a20745778a9718ce2b4a170c8f70c3216fc219805905be38d43ab88410ff2072417082db8ec61d843ab90371a0e121c706809b1caa0b6c29b872a91ef186421980590ec638d43b0875f0eae1cb447b90371ac245b40b883da8c331d5c169804b0866016416f877b0ec638d43b0875f0e5a00740e283b90c32253c4b7817b090a0bc40bf8ef91d96471a4b7c841070f017c1c38a60929f0ee481b88051c29186602c85bf0ebe1dec31c861885c3330c63291d105c244b45f88a228b7f1d5c71a860f0ebe1cb4169881d15de16fc57240598ebe1cb416f8058874f0c846ec4059874e207402c43a7903a0e9a177c29105dd24ce4b7919f0b7a2fbc07889ec90c7356c4f58a09070a28fa2a7c20d03d90b7e3fd82df10c626d43b08b1f0ef61d7c3ab872d0ff2153a336c637148a10fc539454f8a9e24cc3c4894f0db62074336494f903a287a499c81d15c90b7e43189b50ec23cdc3bd8e350eae2dcc1d68d0522560d7416f80b710821fe46c481cc91ef207447b492995722b945638945152d218e3af8e350e5a1fec4da8f2d03020d741d6881d22ad0b7e24582df090921263fd87f9003a153e2a78ac28fbf29645308d7b14b9034e79a80d306b91dee3b1877b06af40941ab477b99261d7c57846778302338430180d7056a26a2322c62b0bd1133631582508993151c242848302fa0afc03344bf883a1dec41642df85be414a02bc6ef0ef62cfa00ec7f7003a02cc5618a93097e2b8201fc04b1df100763fb8ae106ea015c561801d21ca2b64340803e803b17643fd8a510fee2b8423f8a37003a29fc02b8ac30bf247dc26488491e32206411583bb1435132602b88ef1585015e23f8a370ff6294400e8a7f06f60c843fb805709922b3c4318a1b16562fb457744c98fee2b84549895113a9015e00e847f0ff61fdc53f8a51146e0dec1908ae10ff22ad42c9886314361bec6648ad8803b1fdc5708a930ff22ad42648639159e015c1ba83b90992007426184c50ff22a4c3fb8ae1156a136423f860500ce133416182bf1c6a2b9c6ca8689175e374c6868b88899b023c1b182c104220ad403f8f55236913263fc8ab509920dd454987f715c21334561808d21ca2b643bb898b0f063f32266c7f9156a11fc51b87fb14a20c843fb8ae10bb22a4c2c987f50d022b6437d804b07e6254456743f38ff20ee41f944c98772176454987f715c220d43fc8db710322ad45738d950da2321a1baca930fee2b841ba8aef0c062b0c25fc7f9128a2ad21bac5d91c36132423f8a370ff6012c26685d906ea1f7c1dc84be86eb036c1ba43f383960fcc6b2867686eb1fec3fb8ae108fe13243228dd314a2286c51b83751c6a1ad40f78b488fbf3a64494464588fe28dc3fd8a510fee2b8450d822b003a29fc80b8f18899311fc51b85d91aaa1f7c56c87f715c21a043fd8a510642132457787f90c06191455a47df8df624cc82b86ae899311fc51b801d097f2fb453f447f8bb203742d987fb0266132406e83b31f32384c23f820f00fe12fc0c180668993))) (q (ReplayFast.packedGroup 6 0x4a7409a8bc38f9e068433f4b9d880e3712596c08d1039276e02c8b091585271e8c88a6a938729ac5718adb14a626fe3408c1493332bcc5768ae315b628745298789216904c60df810502612636067810102612616067835c93030f2c1e881691cf525f624582bf1c29106e715831519c100ce4cc80330fee2632093c21307520c5c37c8f3504de099c20d9085215a2c64024812710f1106e37c821308362cd2019c99900661fe44be43ed907a06ec32c87e30b023c0c3914037809a207441085e70bd20abc29581691e3d00ce1f689990d7200cc2fc80b2806726143178033006e17021f6c9810b260fb21eec32b07b926de3c98b63092e1c4a036c2930516054c0a5851300cd01ae042808715062d42028c06b00a21d6441c882d0f3e1d64391853916cd01ae3ac883900d2008456d8b5711562d9c37c87ca80a31d6441c882d0042103453587b51786014441c8db7154e16343ac80691472403c5714069883a20b2028cac300422b12027c8e10a15013602689c313b62cb405985f9173a271c4df404d973a26fc034806b009e01b40268051165a26dc71049c7938e18bc8cc49b7928a26da5cec7f913b52e6e0a68066971f084c5b04b838df22e625bdcf99041e401a5b0c41d21a12d2e315865e967f107491949d38eae274a59ccc471c7e1d7c35786ab19c214da59bc2b719bd2cb63fb89da801f003c32e4b27838619ec3e390ec963f0a2c1ef4b1d87522ea2586c31100cd204e35786b1098a08443078066885316cc0c18d628407329c01088130c0a03442148d3b00ce0c4c1014b018eda401a57ccf2d1a912bde3408aae95df26644a98b00855b1be47a341d9855a41740ec4ae7898a38aa46ac1ef0dee183c59a46998de63d1a0ecc69903b1124e2498bd68a5320ec6db44e180ca01843104495892a179c70285291b2e154425e88d509c1020e37e881301052b7e08983de93af409430289d68c5315cc314865a8c5b18b46a045538aa2154c2f34ad996ae39f44698588952346e4691449190b621a4449885509223c0233ec01b159905fe160817f00cd01065398a910081135626a867c954b135431b8bcb158d29fe02c8aa517e22ad24fec9fd14fe29448a28ab48cdb19b466d4745987a2dec78b8b45115e1d146d74ad781ba23b23d8cf330f612b3e0e18dac959b1c9439485650a3d2a4631b8a7495070f6422cc45b08b220ba53ec0650a8e13da077c3651466486c5908a0281d703bc0758b0094db038c1c14a69987e2aba532c58d1739297e02c8ac3159e2ad437a8a50949b164c6314a378fee3652439ca7b10e629324f3ca51149e322452649d38f3e1c92476c35f042a23b41ae49cf8a16179a4e5c4d914dd26be670842319c208541b08ce1042a185c5b885b10d6926a61f08ce10c06209410a8bfb0d690c1e5198a03146e1b6c183475b8dae08ac1148912860f28945198a21024a0c1a1b6c36d06d610fc3ad91f489431e34250499b85da3e924c4c4350d720ca4789425d9442289c12e8a02921b070c41741f7945644240fb48cd95422a8c54286d912191f5613883de8bb320f42ea88188b9723344ec43879482292c52786830fee293436a87f916c22912046c08d139d0dbe5e68b88811b206c046856c83130e6470940ed81da0dba046c989011a47ac4e58a5f13c2206c26c87fb19f2172c67a8df71cea1f544f38d570312266c7e683868b97206c3fd8cf91396136452f89e10b9637dc73a45cb8b96279c2c9881b0ff633e44e584d91ab2043c673899a8b9725444e543598fe62fba046c81b0ada26bc4e589cf103615b44e989a90b9627742ec8049133602341ac8d5908c2348473a8a6384422daa4d4c81b0ada262440d856d1ab21fec67c8ca71cea273c4e58a5f13c2381a046c08d139d0eee3fd89270dfa04ca046cd59103615b44e987f913ba0eec4e5872d17de26a42c9899b19ea249c2ec808d15ed26a64e5881b0ada1fe44ee84d9077626a46bf8cf89353206c4d449d3903615b453189d3075a297c0598cf50b1a27849594a6386b2206c2b68a5f016633d44e989e10b1a20843fa833d18610eee40d856d14be0eec0598cf50c6e26221ddc81b1ab215b44e58a5f13c2298c4f387fb0baa33e465383bb1ce9298e40d856d0c5e26224e5c9cb14bf206c3fb856c94bb1924325882e8d9f1e9c5c786ce94b7193c326882e94af1f946a487b293972b5439b8ade93131fe44ee43bb8ff2277470389ce870f04544e58943131235643da881b0ff6295c1dd838713a602cc0028cf494af2b5440d8cf913c239d485d80e518d10e1e6ac85d90fee1fec1c3883d021e206436890f4870f1fe44ee87f710361fec67c8ad515ae1cfc4a1898913ce42644e784d9070e2e2407b82331b7a208251ec05f0705281e18a90069263210c3d38931140d288e42186490c96281e3d3882f061e1f924f5c32b1d7927a629f858493cf2b2439b8acc93bb2acc39b8aae93ab176c1f949d395461cdc54f49cf95221cdc546445588aa115c41749af8ff633e21acc359146126a63fd856c933727ec39b89f6932f210c8238485090607244c5c31500cd25e632d865d0a5e30224a7c38314d524ce0fa86a292531bcc18b8f470fce210c29a47df8396210c5c143838fee0e0a3bfc63522710e0e5328a590ff2297426c838314b602cc69f8a5e87071fec5328383140e) (q (ReplayFast.packedGroup 6 0x24d23a1c04d0e8523be0268c728ce700cc026867286a301340198350918300cc0268c16801b00cc026800c874f00cc02683a6887b0134019843c913300cc0268e6290eb01340198b1483ff01340ff48738066013449e4871809a3a92436c04d13a121a60198c1e90cf01346674865806601348d5485d806636aa429c04d10a51d46026875088eb0134019847490b7013466c42ff8066013417f4405809a101242cc0331cd1215e02680331f852156019804d1b8521460198ece909f00cc0268f0c909b00cc0268cac901f01340199020856301341584807809a40aa402c04d20511f660198dd68f9300cc6de41f9806601340fc477b806601344e2418f8066063a395c04d12991bb60198c588d7700cc717467f8066387a049c03301251956019804d1d0d194e02680331ba118be01988988b8b00cc42c400980660022275c03310ad0fee0198850870f00cc0268dba86eb00cc42a43578066213a15ec033009a2bfa132c033009a21d210dc04d006621c2105c033009a2172101c04d10b507b6026886c80ab013402a41cf809a21a20cdc04d10cd0446026886481c300cc4264083806601345f3402f8ff21fdc43987f90fee020c0cd88ef06ae00bc396876d0fb1023e6488382805f0d5c0cd88ef01061fe43fb802f0166023c0f78211042a0ad416080e10d5e1bdc40586ed21c242a42d983df064202dc7478375103a1cc41a6837d143103861ab8083011e084402582c104160ad415d821500ca066c3fc87f7005e1fec32984c30b5e16c40f683df016a0e0c1018e2b1012073c6b880e10221073e3fc87fb1fd2249c0e742039e9a43820f6c7f90fee00bc04184c306ae023c108820b042a044c51e419b8ff21fdc017902501061dec0478211042a0ad410582c116222b7c51e40838ff21fdc01787fb03360e1c1fd87a109d60d5c032875d0b0a020c87c87291f960e0c35581eb056e0acc0f6804b00be09941b08f3d130601fa0f6c6fd0fda2024133408383360e1c1fd87c70f0623bc3fc87f70e42020c0ab83df07c620844824083870e0fec3908e970a3a066c3d0835700ca16143ae87a311de1fe43fb802f01660e0c22282bd0b66020c02f895f0406467410d40838ff21fdc01787fb00fe08240f682470762020a15ec8071016203c3f6831305760af41ad805e87f70e1c0cd87f90fee00bc812875d12fe1c9429a82b30fd220143f34387870e1fe455788ef18762ae21c3c8ef0fee2cb45728add152e444c57586d5190d0b965378d5713d9078e8328fcd13ed066e47785c50ff215745a9862f0fee02cc095cc6715c2419402c40b38ff602cc52a88ef0ff61fe45228a470c6e23040598a55004229443c487f7025629244198a4109b21b647e68c5113ce292c5ed8a4282571fec3fc8a45148e078c46040b38ff61fe433f91b10caa291c0958e5b009a1fec33f8655148e1fe40958a051182275c52586810f9229441c391b112461aec1c1819b05160a4441781850166019c29288210fea20742f4874d015a05a483740b3940a1fec05987c914a2275c1c386bb0706066c148882f05260a2c0a5882107c60f6c1728a3f07f6288406f8ee483c72544520419b8e521cac69d819b03c61f1a35dc7fb0cfe275c05987c914a20e1c3fb8b75147e257c02f86bb16e634ec394495f8fd6329c1db83170f46257a35dc05f1bbe0eb481d46558ff6275c52587f9148a230432a87831f9a290232aca4f0ff6275c05987c914a20e1c33f87f70e4a1c8c28a851d17a2019c35d82b5056e0a2c1c1865506c2017c3f5919c8cab0e0c03f865497a318140594a4f8ff6275c05987c914a20e1c3028d3a940b1fec05987c914a2275c1c38a050c0a48c2502c7fb0f9229444eb83870f4228146498722940b1fec33f8a470ff204ac8d88e5a93af1fec3e48a51016629043fc8a45118235b44eb8605169d275e3fd80b30f9229445028a4f0cb2130c3fb81bb1bc61bdc33f89d7204a017c4bd836305822b7c1c14a058ff619fc52487f9148a02cc52088c10f92294437b86890f262ebc36e8a0512a2275c5234bcd8c1e34ea5e1c6af098a130c5e186b1107a401c5e5c7fb0fee0b0415d8d3d07b2114452b4bc38ff21fdc4398acc823f1fec3fb811f0f8d2e1614790068cff1fec33f80b2969f1bdc53ec7791bb51f263fd88c101661fe45228a411af6292433fc67f0bf2291a33fc7fb0ff229144608945148102ce3fd8a410ff61fe452287f70166291c31b8a4318a223022c4c6dd175d13866328cfd070616242708655992228822c4cc91140513865908a33190229ea20cc83d0dee18f408f87f909c2157c32a841889c319ec0be8a7d22ce019a20cc83d0dee18f408f88190042157c33f882f0f920b9c35786b1083213847d98588883307bc08a8379200e0b0469e8d2918ca0e0c077c0ef0343287c52a8b2115c903be1bc8b4f01de2e1208fc5db00960fcc41e87f900421e0c043841903822f2c5e18379101a047c33f87c910e606846f186af12f63c0c39448738bf200ba0d0c02108be1fe423b88730f06068223bca2b08ee29ca439ca27152e2fb4537445f946229e45f68adc83433f340ceca33142e21cc572411f9006176c02583f30382191c0d181a1033a04bc6508383234244d422f8011023d117e7938fcd08bd2f0e0e0883d0bb604d45e188189797070441e85db0766) (ReplayFast.packedGroup 6 0x289c0968df280231fe405980b901ca04243fd809512de17546538011024a1bdc2ec8379007904965078a031a8a278a008c5d5012a329c0598445070600443fd810901ca1fe40928a350d120972092c5d5012a329c3fd896f021202e437b85d906f202cc3fc8125150e27b450580f1185d04962ea8095194e02cc222838300221fec4b7810901721bdc2ec8379005e1fe43fb811d13e2283c021822b0dba235412c411d825a136415c84611bee1a244fd401181ca025405c86f7005e1fdc1f680111bc625ec5e1410981ca025405c86f70bb20de434a802f004202cc3fc87fb0fee2b945588abf04be28cc084896f13a1042653d91f5181e0c6c0ea889a81cb02e404a860f169d02e63fb809501720394059883d123a27e43fc8ab101e200bc4928abe81cb025405c811d107a247401785d5016603944d683ad0da2042411581331ad20d6c0f78ddf024a27b41c2825705e2120c2458433032a361c4d083df0705049604a80b9023a03941d6813306b607bc0598109045617544d686d1107a24743fc8125121227c2099c60b208d0496059802f0ff61fdc0968df31d7227ca084c0950172047401787f90ff61fdc5078109141604b45f7411d8dfa0ec42ec40e5812a20f405c891d005e02cc3fc80e5141e284458489e281cb025441e80b9123a02cc3fc80e5155e098c4fb40e5816608ac3fb809501ca1fec41e80b9123a218c017812509ea29bc544892f023904963fb80950ff620f405c891d10c602cc3fc8a731ee6479c3c18b8513120e0a08ec43f0452244a05cc02f012a00842ea80b30ff21fec3fb80b9021e25bc22f847701ca067408e8a2d123e34b45128a03024a08a41158912823b1a0401780b31296293450840b9805e02cc3fc87f713ae02542ea80b3026602e42338ca7023a164c930826b84d627b44fb84f513c509ae1908cc9142a098e2308a8c8173175404a813301661fdc05c8681249629e47b189f681731fec04a802f01661fe405c811d149a289205cc021017228b458489e481730c8405c8dcd19e102e621f8bed017104ce01087f9155e2ae45158bf301661fe4653894b141d047604a85d5005e02cc3fb8abd157e29d45168ca71296284207fcab91b2228aa05cc0fd1475025601780b30ff21fdc05c811d0c1a15741358263053603fc05c860d0fee1fec3fc811d04d6157405990070b6204cc04a914507060db423591d682671fec5bd813286db00bc3fd8fc1103a342c046821d1e0643e214dc0ff017218343fb87fb0ff200bc08e826b0aba175405985b3200e098c06e8095228a0e0c235840f23ae2074046828b1e662d42131cbb906422fb45728add19962b1a07fc0b90c1a1fdc3fd87f9023a02cc135843f0aba1cb480382c3058a0a6c5dc82630642351407f8027092601645728add0856216a14dd0b716bd098e135843f1772351407f805915ca01ec56e411d8c1a02e43fc87f7023a1bec4da88130e5a06ec7e9411d817202cc3fc87f705a604745588ab514e6283c3c488ca823b1fdc16980b90baa02cc3fd836d05360c1c2e98263023a00743c4843d04560eda21ecf8f13961b2208ec7f705a600bc05987f90ff60fcc4e2811c853702e42ea80b30ff604cc476900710c6019414d821509863ce41ad807f070633f415b854f06522e4a1b6c7f705a602e401785d501661fe43fd8809101a0db4307929d02920fcc51b89d7138a1b021b6c80d10120de43fb82d301661fec183863d0ba60c8400e82630f122d6433784f9087e29bc504836d09b2135c21e44f986422c841dbcbed1411098e53d8c81142d02e601780b30ff21fdc306826306f220341d683b7077202e44eb87f70ff200bc1f980b309f21e2455a805908c22a4a27cc7f70ff200bc1f980b304560b4c3fd86c1138a2a1c4f8912d1456010c190836908663d843fb86b30d6213140dd90bd0ef90fce5078a11142e251450540b984c60edc30680b9142a286c6608a1e8173098c30683ad0fee2ee41bc80b30ff215741dc809501e20c841f9894715c22b9456a87410dc207ec16e8b170d0e1a14201840103f63c141a681cf01720dd21f9cc2f0165098e131824b0baa210440c87f70e02098c125802f1082175405987f90ff61fdc02583f309f2275e5588abf13a32c244fc44f984962064368802f01661fe43fd87f7045604744e2893715562ad454389f10c761e241c289d10d8a34243f884f906d1274664e80b2938b04b44c1c637206225e667389f2823b092c05987f90ff61fdc3608789156a016454990fb01e20e14021811d11d91b0611586c51a121b243f787f10ad624dc54389f1070a0da477a84f98d82112c07488c084c7175401780b30ff21fec3fb8263141e285c084804b141641941f989e284c7175442088190da200bc30687f90fee1bec27c83dd04c649021eecaa50ab9098e2ea88410c1a206437d87f90aba00bc05982630f12276a131c7f70baa210430688190df62d4c3fc855d09b21b4427c80b30ff6078c5d786c916f600740e583f30fde492c13185c3184e122c07a836707c60384585403380660f72026c04d15dd076602681d8929b013478f493d809a369249ac04d00662a42248c033009a12423a2c0330e8903ae019804d01d5248e019804d12f11d6e026875a894300cc02684a0812301340198090800b00cc0268004922701344894905809a)))) (q (q (ReplayFast.packedGroup 6 0x1fe4059802f007200f401f824b009602e40088031012e02541158cd701ca27c44f6826b09b2047437b86c90f060fb2072c7f9005e335c589409799ae260c5158b1313e1025612582d301fe43ea047c5430e9d00c601f824b006100fe01c8013002200fc5548a29141a2d34047403f807a00e400987f9005e004466b80b3007e2aac5638a111512136404a86fb0c7225e204aca2d157a087c6608a7e807f00f401c87f9007e28ac75f8a26807f00e400987f9007e283c04a86fb0c7237544f84095843e157201fc013007e282c5f889ed0c72043c37d8b52807f18dc628803d807200bc00980110ff21fdc5588aa114662fc44fc8639007a285c37d90ca807b2a845588bf113f2092c1dc8aa1157e30c405b803e80731fe4017801119ae1fec3fb8095009602e404b856b0072025402580b9007a00bc3fc80b30fee24dc5558ab1150e27c4507838500861b7411580e524d23d8408440e58dba039204bc0390022025402580b9007a00bc3fc8cd701661fdc65c8db313062a1c50786dd0ff200bc3fb8cb9009602e404b8a0e82131fe4017801119ae378c53440978ff22a1c4f8802f155624dc00983ad002203943c192690ff22a1c40e88210e5a0f8c39180970a6e196455740e5816608ac021838504b2096c68482a5001900e60088095009602e401e802f0ff2335c05987fb0fee0b4c1f980e5197208ac4e2893715562a1c55a89f10f120e140218c311d5e096c01c86c901820bf417b872a81cb1fdc3fc802f012a012c05c83f305a602cc3fd80e515622ad407fc7890d8103963fb87f9005e0254008804b0172335c3fd856a8173004c3fd89d4812b00f43fc87f7136a02548658ab0812b26d401e8013005e1fe404a8ca70aba2d4c1ee8c50812b26d40088013005e1fe466b87fb0fee202c2ed8049012a15741ee856a812b0eb4420831716d609bc0f38b1904920f041758540807b0044009802f0ff2335c05987f7154200c44da8b4d153e26fc1c140318fee004455080130ff200bc66b80b30ff6012c4ea8030802f0d5c08840138ff200bc05987f70026275c00987f9002202cc00b8095045600f45438a6f13da10fc4b440958ff200bc072403d8ff202cc008802f19ae004c00b80310dba00f4539843f012a2ad453487f9005e008455c801119ae173a01ecdf305bd00c64f78a991be62a1200bc0130ff200bc00880b3002e33fc0178031002202cc3fc802f19ae2c246f98a88806327cc75f89ec802f004c3fc802f002202cc54c89f114e62a1c00b8aaf136a28ac06180ff077a07dc1c14017953212dc83c8a9880271fe4017801119ae1fec00b810f003a00c40098a99150e00f42ae8aaf10663cbc3408ab30fea23ac657403d8ff2004c5398017005e00443fb86fb136a2cac0928a2a8027005c087801d00621e243fc802f00221fdc05c8a7115362a1436c84d916c63394551803d002626d48a382e08173005c08780310ff200bc0088cd701661fec3fb80b914de042437d89b51656289c092cbed05c104265a98a8d0d02318c0cb8a6d144d02e600b8031005e02cc3fc87fb02121364087801d0f1200bc05c8d3f1b3d02e626c810f003a1b643c487f9005e004466b80b3136a323475f8ce5127629d4516837b109900c600b87f900221fdc5588a8f14f63e5456a86fb136a2cac3c08a32802f176c08a8011005e02cc3fc87fb0fee005c1d980310f6a008441e881905c202e44a38abf023f001455040b9805e02cc3fc87fb017210fc3368a7314de314453840b98fee1fe4017802105c202e45398a7514de3afc53840b981661fe401780e504561bdc36880b915322a1c5578681183a2df4269802916863da40fc40b981661fe401780e507021bdc3fd87f701722af427a8a8881df086c08840b98dee2d94590875b0fe213a2018c01d05a600c43c480b9087e025205cca731412447c53740958f1202544658a0e812b02e43c491228063012c5588abf14f647d450b8381060224940738135034e11ca00bc011005e02cc3fc87fb0fee005c00e82d3060e02540778a7b142e2fb40188ae5077a0e0a077c321021203bc6ec8a08821310fc66d8a73128a29ba04ac0950212335c4a38aa114f621d450b41098d021e240778a73175e29ba077cfa901cb283c05cca1114163afc506409595aa29e450a8fa91461005e3fc802f0022335c05987fb0fee008400b809508be1a0405c8c63144d02e605c8a2b145a3afc51440b98642335c6644095833a2b5201ecdcd1d7e347200bc83d0042012c2ed80110ff61fdc37b881906f2005c5998b351bc61ac4396803d19fa025201ec1c70bb600f40c0812e807b006c3fc87fb172e0214699908a802f176c41e86f710320de401080110ff61fdc4bd803d0e5a1dac00b817f1a2234a41ef809598ca20740d0403d8dee20f400886af007a0aec27b82170b06006c263401792f607bc2ed883d0dee20641bc8021009604543fc87fb0fee1de43b681c7042e04bc00b908b0706319467e80ee807b20f437b8b9912f6176c40c8379004200443fd87f70d5e1f94263811f0036085c1608bcb1a52319427081a0802300bc3fd87f70baa025441e80b90dee0394008803d021e2c0480386b1057610643f2403d8022039404a80b90dee20f42ea863d1602204a008c10901ca02542ea802f01661fe43fd87f712de329c0088a2b13ca) (q (ReplayFast.packedGroup 6 0x20841f1835d016e073200ec02f0ff200446c4801d155a00f408a808f11060162047c03d022a1fe4009801d157200bc55587b5012a0eec0478a2a812b24dc0028a98811f00f408a87f70ff2007455880b31cd6249c65386f7141e252c557403d803a00f43fc8011155a00bc6c48cbe807b023c3fc801d007a28ac1d680131572004401787f71562362405987fb150e177c5b98b4f155e207441086d50e5a27741f1895f06b6283c6ef8c370d81023e41f87f9003a00f451583ad00262ae4008802f0fee2ac46c480b30ff6329c40c8a0f0da21bdc11586c110561e0c40e88210e5a0f8c4b18724807b1fe4017801d00222ab40098ab9016627c43fb8ab1126e3624543802186fe0c8477a8d7710421f24225823306d100760088013003a00843fb8a9715a62544572401d805e00f401085930166007419087f900223624047891701ea1fd457d868d103a20842f383750806100429581ce811f007401e80210b2602cc1908c9107061fd4027c593005e1fe40088d89016620842f483e302720f6c2198094808313642e1403d8042164c01787f9002236240598c4300221fdc5658021128e0074233802f0ff236240598a8f0b260f9c16b8d771c223972010c02f0ff200446c487f71c0600bc3fb8abf00222aec00e87f901662a240b88021157a1bdc49389f3009211846908a631421008601787f7157e2a240088abb0ff205c400e80b30ff61a0436a8f1b175e1e0c3f5812c803b1fe401780111b1202cc3fb801d145a008401e8abf15120eec26c8d7f13e500f6017801d0fee00443fc8d8919ae02e2010c02f0fee004455d87f902e1007600e80110026164c01787f91b121fdc6f7802f002200843fc8d890b2602cc4928c431a56245c02c8ca3103a20842f485e70e921d1c0b484970aa2015402740319bbe1c92010c02f0ff200446c480b30fee00845658a8b20ca242c1dd89f4804300bc00987f901661fdc0108ae5128e1ed44eb81150776047a010c7b50b2600bc00987f9002236240598bef0dea2a5c49789ed07760014542401d8b26023a009c7f9005e00446c480b300261fcc19083290706038c78a825e802700843fc802f0022362405987fb0fee004c0188cd70fea00f404b85bd122e007407880410252279421f868d10cd00766c48cd7012e16f448b87f5003a466c48585bb01723b843148a270b0e223a05ccabf17de2a2204bcd89012d00f601087f9005e00446c4803d012f32fc556403d8042004401788490ff2335c6c487f7016600f44a38acb157e2a844de8e0f01ea3b8424a403d8042038c008802f0ff621243fc8cd70fee02cc346868b0d0200f44da8b690d7d00f65648a9f12862af431389bd1e2e30f407a885c80631fec00987f900221fdc01880e3012e02e401e83a481733674558403d807a008407183830ff61fe404b89fd002200bc6c480b30f1202e44d781e3006a27c205cc2e5150d025e1d98e3110522f7a01ec02f0ff21fdc03c8a728063008400987f9005e00446c487f7103602cc01887f5007a24dc5568aab156229cc55a8a2b15f61a343408789087e3e3c1bd86bd1d7600e45438c0508ea14ac2f3403d8ff61fe401780111b121fdc0598031007a10fc17191f4807b1fec3fc802f002236243fb80b300621fd42cf803d127e2b2c5178a77193e025c6a2837b1f5203d443d8ebb01c232141a683f9019100f6059808f007a245c630892a807b1fd400887f9005e362405987f7007a025c55f8a7b1f1e03f40ef80f506ae126c69540978d1a1a2c1ab80f5012b4a842e1408f8ff200bc0088d890fee379a01ec03d06f601e201ecd450b3e0da41b581df01ee03d401e807994ea29ec4a88a6e807b21ec75d803901920d2c1a683e5007a2afc2f485e7028a127c01fc4eb112500f659080e0806300c401e85930b2a2aec49d8abf14ea2b0c42d8573186500f649b8aad15562ac45398ab515f6166c21f8f8f01fa0dec1188ebb06ae13ac4458039022215e432f8d6f035a03ea01cc3f90aa9004e01087f9005e004405987fb0fee20d40098ba119ae410401e8a3714be00e449b8aad15562ac45578bcf15662bec2cd8d091d661cbc5a38357180a172a01cca5f146e2e843f78df50b262afc5608f110da61cbc6b38f41227a1f5a018ca2b0b2628b2009c7f9005e00446c480b30fee1fd401f8031139a2aac0098dd5007228aa01fc7f7007e27848208d1d154100fe41a87f9005e00446c487f7233600f630a8ce116ce1dd44164031804201643fc802f00223624018892d00721a542cf802100b220d43fc802f0022362405987f7007a0c646a8882d0a72023c355890b21c204ac3a2403d804220d43fb8b710ee606ec3ba818102fa05dc01e83b914cd00f679687f70376167c3fc802f002236243fd84c909163854185823b0df611948ad819f0a4616ec2d184cf095612a43598207016900e641a83ad00d23b545b84031906a00843fc802f002236243fb89e1002600c41d680691daa2c1a018d24b00f21a0462887451591004e57b8ab080231fdc009803112d602744f0802110821fe4017801119ae02cc3fd8cdf083e20b439682c3057e349459f92710642233401c84d505320c7c06185aa807321041dc81cb238225f2018c7f9005e004466b80b3007200f401f824b0062012c05c8097063a1b7404a4097a4c228aa04ac7f70ff6) (ReplayFast.packedGroup 6 0x441df43c380220f0a2a0c01114a514ae0088aec8a53004442245278022211a291c01115e114660088a948a27004455b451180222a9a27cc011147113de00889fe89eb004440144e980221c12273c01115c512ce0088ada87bb0044381419f80222bca03ec01115a22bc423383dd0c4a18ac1a5807d0f8e48740ab85f71042145439089931fee098203ec01115a22bc41ee801115a218ac1a5862509ce2bc44a98bed16ea208451c894f07fa263c03e899315b63c1442b82c9096620bc4878157120e067a1eec011154e39344a987070f6a2fb440e882118da196c1fe852f129a0f7434a8a1289cf00445688af1154e1ed455b909d1c9a2084008895307fa3dfc61e87af0cb613b42a6841e831b179c2f6818d1fb9138e2c98e670bd1118e231814489c303e426d84eb1115137627e85ea89ab1a143438872899f00445298a01150113260088a53182a29aa263c0111779068e193843c80db1c940368722819b033405a419f8346067c2fb91a3016912ce52d8970895300444a98a6b15d2050c09e843c877b41c42a183bd1f3240b479b9010894f00446218ab6803f093400f44a58c6619ca24dc8550bd503fe0d980fe81231c540488712892b1c743e4449383d2264223fc43d0bcd11de43e80fa88eb1634664446b8e462bf42898d5500cd118e446811088c334d4033429b835a0a6a22fc0c9069d10f62838501002d10ee0f78e7c88573ccc394872516a21594541442986260b1a212ce3b0221107e0cd8f5288371d5c20cc7250e4614d483d4405846a076c0038c00851b029414643f398722c8c62943ed873230e45918e1887bb168c2d687ef0b22031c440820305560abc35243bd81ba444214cc2990a110eee193837487731c8c29a87e6876f15e46df43b3880e0d841ae83a904310ec620e8b2882c3185c0b043ad9df638f2022c04507f621821d2c317170501b6148828b00da20bc2888fc517350e8641d8b671b4e120c0e48b0c870711446e041e78e96066a0c9c0b70ce902ee1ca8455090202ec0c9808506ee1ffc0f3437b8396175c3058c99208e472402543418d420d0440f436d862e39da1afc16f08090d2e0088ac486531a341ba431f81a204ba18ece9f042a337a18cc795154d0c2e1098b711872394a183c23308760da2174c3151b590b9606c8b3485c714042f342e1876a353216fc3950b06160422a899685a7429c66f42bf862e470215cc4810fb61212152c32702890a6e221846e85330dd446f428d81420daa0e0c7251fc21fa209ac1c1020604d2137c82f0b0219247a2426b8a62168a122c245048e0ba41758d8483a3319c5438745144d059e0518167028905e60bc81d084c71ccc25985770a0214ca0a9c15307b5097e2d381670bd10976317866084870fec46b41e783ce090a12dc4a50d5d02f605e80c5002d096629a87268493171430c423b86ce2df20dbc3ab036d081e6db860319c20a2c8228e8508f619dc5db41cd97ca4104294860315a22bb454a8ca91589048e6db85290b9a209467086150c0620a40e68123236a017c52c8a61161e319a0e6c28b21f2353c56685190ffa1ec20afc05f129d048e1da86030a5236dc820861719c2185410388290622057c2d880d103d60734417865121e2460491e85610246171a0e6c1050c82068c2e387fd039907ae2718cf282bf0c441da8e990262057c11d84c3094a200439486ab0ffa1bfc0f582668477040405a421f856a338210bc6171715058630a8ce10c0640d40b0828c840f18546708603051219f2102c24903d61e8c39241998322066409a41f9a1da16042c18acf105d07de3c782bc80f71cb403d41cd894e07320f1c97b1e7d073627191dc83030604212412f83823fa409741bb9392131435441a196ce426a0cec769107217bc375860d0835024613c82750121065e13d83568037021c04284e7003609220cac4cb022105c60f689010ea504b606e8ce110520ebc839412b99c20c54378412981ba0ebc109835e824b13dc7158cbd0b09038626280e0823f01844d982bb1669047606e83990b9a23b2087c6f9072e4062085cc2521a5042606f8cd500cd03fe0d682fe81cb1a243c486c30aa231da04bca37012d038e044839d08aa2eaa059c0b3105d03863b586b68173081458e40b388b60e8204bcdb515d102563c68bea811f0b041048399130901e608580b480b31cfc39e8110809f23841fa8054807b287492a8a52805f08344b0401d836606b4009d15d022100463fb802f0022004c01e801d15ca2b4c56385932129007600e8011009e29dc03c805917da28ba03cc7f9005e00446c48527009f00f400e802f0fee01e401e87f7009e01640478bed14662544513408f80b200bc5f68a2c80b311fc02c404f807a01640178b75103a20845f683e307fa0ffc0278a2d15360ecc26e404f80220074017882107c60e0c3fc8cd700b204546c487fb0bd2179c09c852b07b619a42318185009e0514448889310fe080c06380270b49013e01787f919ae00f405987f7065a03d43fa89bd009e2a8202cc0590022007401e802f01661fdc4f989f913ea164c7fe82e480b300f4008801d005e02cc5848abb1aae29d201ec011003a00bc3fc8d89198e1fe40098ab9005e0074539801117da28ac08a803d1cd638c406e8428807b1fe40098ab9005e007453980111b122fb451583b30fee))) (q (ReplayFast.packedGroup 6 0x13e42b2862b0c6618d42a786830d3a1e323d7c3d10e3204e427e829e8f33158415e804d033607d4727478d8aba10e41f287f5134616443b583ca832b159431986350c56005c2a786830ac201a42ae843903ca00443fa89a30b2206543b5c27904f601320cac3cb18020fa40ca41e58ffa19da009c72d0a9e1ce439d86950ada1d3c000801703ca1ffc009472f8c9a147441746bd9c5a146209dc58d02751a7641c837d905a181c5b3413b987e1462009c6b90e761ce434185610e5a1504222869d09f2004c35e82790fea16442c586ed0d76221c450811107de3924675895b06fa04ec11b80fb06e11af600984f90a8211143418561134600a41ab83cb07de04422d0c541088a1af42ae401389f2150422286830ac2000c13d81f5182a1634009872f0d3216842ae469990721a62397c5410ad600f41118d8680271e9c0c28e4f00260f4234ec5410e761ce4341872d0d3a09ec60a8003088a15942b0858d00d215741e8801d0cb91a7639685650ac21fd435d8069022239342ae41e58e5a153c39787390e761a542b6874f0002005c34185650ac2139c008878d0a8211143fa8799066a01a42ae8f730d3a079437686bb116a04441f481b30ed60f2a0f2c27b03c91a7634e8d0910b11e662a08683005211143fa873b0e72158427c87990d7604441f78e4f19d60f2c34e813b04f22e5446085188f331a0c13d878f83ea079611881e48f1b1a542b6854f0e76000439687390e9e005c3c084e68f0b0e2c27b41b18ac21bb435d88c3022206c41c88e488f032d54254c58b0345005e19184f9095201a419783c70ce20cc400b877d900219da00bc55d09ce200400b47738daa146200bc5650ac2144c7bf8e4d09b6005a254c3c70ffe19c2231c32309f21fcc2b28561105a30e4303862b0ea501a641c806880031a543a7856d0a222f9400043cf879e179424d43cf879e1c3c2f54197888a1fd42688e170b3604440cb83ca80031a542b685110002180a1bbc7ff0a810b2627c85410cfa3daa11ec4e700223f3210fc01101673f3428c40018aba1a542b6854f0e761ce42b2862b09521dcc231821f18da0b24417862b0aba1104288894f0a9e1a0c27b80010e12104c68d8ce1056a01aa000c4f7059220bc4a7855d0a22153c2b084590efa040c27c800106f2169440083770ad6144c11e8593190602ca10fc5650c561574220894f0d060a9410f87ff09ce09de28c8fcd0347200428940018d06000401c8203039e224c3ec81a304ed1df62098188843f13dc288821d0e12104c68d821f1e851c262a0855d0ac213e433e8c63000200e42b7c7d9039d0a962ae8c6d0ac9068e0d187f484ef01c438c82770fb217ac15287f488c712a42b2855d0a9e1cec39c87090a9e18ac28280730ac2179c2f5856f0b3606cc231456f8c56197c2b785188e131594315855d0a9e1cec3844775836606b407747738a9e1e643cb873b0aca18ac2ae87098ac2248a254c5650a9e1cec39c8561095218ac38444a98aca18ac2a7873b0e721a0c2b0849b0a9e1cec341870f0aca18ac2ae84390eda0f1c2f484a90fe91db63f985e507a1126e38c85e704f6166424d47098f2e1e6438485eb028204f4077476b88e209e418244d19d2604f4268475b88720c8c1e58e81010609ec2cc88548953253c19784a88ea71d4c28385e68ea71fd4128832f10a91d3e2a7852b0e5e12ca395c54f0e6214aa393c1b3001d1c1610884288e0727ac5aa832d087a0632380c58d1ecd0e062a083810ad51bee288864f987a144a310cb5509cd12463f7849080030c94000418d8fe6063230fc44f0df501b67c3806c8acf01842b345e38bc6187a30dc5e30c41147e2f1861a8033178c00c434b8bc6147a089c113069517c62f8834a8c0318041a546058c0a0d2a304c609069517d62fa834a8be717cc1a5415182a20d2a0abc1570695180e301834a8c0f181c1a5464d8c9e0d2a323c6470695190e321834a8bff17fc1a545fd8bfa0d2a2fdc5fb069517e62fc834a8a37146c1a5451d8c9a0d2a28ac51d0695135628a834a89231fc426a40238046124237fc7851809000600088ee8dfb112c64b46fb873e255a12fc58d04bd1bde0c1904a8de31be4464452d8a5a233a171c58d05c5068603281a0817b008c05e406b9b8a01aa075cba701d51b8620989a88da718ac60344d7875e209a0ffc6db09ad009e0138898804b00940ff450d80ca1432360c02710b90fce1cc83f286f70eac1bd41d9804a07622fbc76319750a7e2fb834a83e314ac2b284e7045a14620c3cc650cfa253c2b284f90aba15041f28c61181e17541e5803908da02a414f81db030d041e08381f0819b040406646bf84621aea35ec3e507951a3664884f880230044736431980220c6233ec01122a500f6008803c8cef004484e46758022461a339c011133119c600889c6809b0044026466d8022270a32cc0111b451946008921c873700441cd46498022252231ec011142518e600889388c530044338456d802215b2313c01120e9186600891948bbf004492745dd80224852130c01104c1176e008910a8bb3004488045d5802244c22e9c0111855173e00891968b97004463e45c3802243ba2d2c01118bd161e0088be08b0b00442ee43c580220f122b5c011143915960088ad08ac300444a9455d80222a022aac0111095153e0088ae8877f) (q (ReplayFast.packedGroup 6 0x13e41308389176208441678067098a1aba167c73d0e7e1cc42b284f7036a15840b181ed11760b3a08dc019000212cc396852302360d644a78323135e13e21acc3e10aaa1be435882a98422338208dc02b0fe6046c15443398c12124a154c4f90a2206ce58984f68237144400085230fe612cc109854b0ce22c9408d41258dc203e6209835d06b6443c13e402b80562004289856500560d9473987f30a322fbc017c7ff09cd00ae01585110032157400084b30a9e1cb42a0867106420cac19684f90252037437085230e561cfc39e85190a4e03e4838802e81f313148a586ad00670854092402f8aca158428986771c9a073c08b8374805700040158523005e00642ae854f036600cc07c87f30b4e3d5c1bc833909f24a4c209829b900219c20d9c7f304d505be138903507b100ce29181150aba1fc425985650e5a03e401184f900661ed42aa807792b2118c4a740338fe615843aa80b11202240c47f88bf0366237446385a70b463934007816f0c6a18cc256846f08e20af401982f5071d008e29187f30ac21cb41918325064e008c3da80768047253c2aa882d206a008c30340f99002177203bd169016100ae01780190aba00042a7873f0e7a2fb4259854f09f21ff4273802b00ee20842b583e312d901de2a0832b074d008e8b485a70046168a017c115005e01dc27c80010032153c29186770a261fcc25985650b7a0a6c07c8c328537039c2b285130536148c33b859f0aba1fc4396894f0ce210e41cc8e4d05521ed439a855508c50aa6291855d0966158429580b118fe0aa4157858500962ed423840f98b7615344ac85550b4616fc3da8b450a5901de33b8513003215743f985650a9e1584726807711c6074414d80f90b7615342df857c81f319dc28985650efe0c9c19283210fe615842de80f9110e0fec08b8518853714c461e41d18e6a1ccc0884077864219dc00c855d0a2615947268327064a00042b0835700ee0fdc15481d1088606b423841d1910a03e44de40778ac201dc25780b180aa240c3aa4077866a19dc0e88564805f19dc28980190aba15942a785610e7e1cf4726820311022fb4726811509f200ac2a0832d018e30b2015c39906b10066058802b0032253c338802f0a46144419184f9073e4ac2017c671129e0c8c27c85111ff602dc4008c2d0a2500660588001096601dc2a0832109f2258420383ab005e269c4c280630536021400c827c853701dc2a0832109f2000425980b10756101c669872d005e26144d384c10d5e15ac2a7852303d21caa03bc02b0a2202c400085650e5a200433b80770536148c1cf83598fe61fc495985a710420cf427c429b900212cc206882d1072181c29583ed03a101de2b2807711ce04e400940778056144405881150a9e15842918731000900ae058800109661cb401586030c020a6c8f684f900ee0c842a0429b929e19c4809832309f100ae0588001096600ac4a7867106460e7c27c8e13135e047482385230a260a6c395402b81621fcc2a7856123da13e41908325064e1504400867706b2239c291873f00550d6605891ed09f20c842a088010cee1fcc64140b1800212cc39680b10a8219c419084f9080e0d644d785230e56191423f872d000212cc05886710a820c8427c8359135e148c39586451172178c3968001096602c43388541064213e41ac89af0a461cac322840700ca150c3ee83f30bc11916300860500ce085485282872296123e72b807e83d31b4437581e8801b003428c447f84fa0fce09c80130ac90d6628884f70162150400084b30ce20c8427c8cd30ad6159439683590a4601a41f987fd1792144a1f9c52b0a9e2f0427343598a220cac27b854f0e7e1cf41ac87fd09ce0e9e11587f30b4e168c5c48821091e0e9a1acc5130cee273214dc5ef09ce18040cac9450a3102c63ff84e71002144c33b83590a3101de22786010c0a40dc86e806707b20ad41438e57022500ae23f82d70a45004e3f9864480031cb434a856d0e9e004c4a780011072344a000c0770fe6004c000854f0d2a15b439d87390d0615942b0855d01620fcc1908325064e065419e8339018a030c05e829b08da11bc10181ed0222213c44588b101f22cec4de87190a26140c24b87fd0eea139c0158b8887e71a542b68001002601dc3f9894f09f20fcc2a5cb2500b9065634a819487e7253c27c84130a9e1a0c13e8177027215941f98067099a181a1f9c20f07e5124e303806687e715ac0f786bc84fb0f7c334849283d3313c27341958c7216aa042c085092601aa058c94f0d2a153c21985dd032a09f427c841307323d0c5c0817706b60d746ef849303d20fcc04280b100330064303427d8aba1fcc2b08325064e110c220827d043645a4088427d8f2e45a40f6811111620d5c13e8503165d0656219859f0fe6253c34a84f7032a2c4c27c419588263d0c5c0910f06ba0d841cb8dde80ef01dc2a0800109521e3203bc0010f1a065400884e70026153c34a874f0ada1cec39c872d00ee1ec42b286330b1e164400884e7129e153c2b0822b046215ac35d8375022222b45bc8b2f0aa2152c5b186d10f9215740d9865e8f9320e418b8fdf14ad01de2c785910d061e5439d85610f6208c41ba80768f631dcc7bb478d9b72153a0cac0010a9e1a0c00bc7fd0bbd004e34a80010a9e1d3c2b6873b0e721cb400b8013032a) (ReplayFast.packedGroup 6 0xe3c3b587ae871f18cc31a8689088e195402688bd02b50e1e2a7831909cd008e2b585410bba08ac011436f905a0d66303903480ff153c27380190a22003c3c0807e82df440c289410d8f2a1a7203fc56b09ce15040e9854e804715042ae838106d1006600780010966153c39680190046148c395810d129e01fc273801102de146436886f902aa15ac2898241989e0472117c54103a7313c36e851882df139c291816f0ad6017c6ed8d8106f2074c1ca854083a71114590416f824e1a320aac4e70d122ebc36e8c910ad6049c27c407f929e148c2f7807f0d521a3203fce3d129e01fc106805e80ff1bac0c785ef129e1ff4289805f1bb6304403f90471b023f547a4837909ee3bfc2a0410d8046148c3958019000212cc007872d021a1ff4375818f0bde40dc3ff854102de0c5c3788cc518f2053406a83db016a10cc22980e702aa08841b8416f8bde1bac0c787ff206e38f40b7845308a21e9c120815509ca31e423e87e282df1bac71e8d2f031e078c1ed814d1bb5043601185230e56006400084b3001e153c39684e7002204340b785130cee1914398856109f20b5c5aa805910da227c2658869118a069c2b581d30dd213645c485c1044208c40738ee30a81074e3448bf91a1244f41178404834f1a240cbc5890a3105be27385230b6a065c2b5816f0a31065e2738689078e167c2b0872d024e1be427c818f198a027c3fa86890e7a1cfc16b8059040622a42ce849d09320dba0b7c6dd0d1205ba086c4e70d12148c2b28b5515f6164c2cd8513021a15ac28c86dd02df31a408ec8010a81043641083e30966158439681270df213e416b805906ae074c08e818f021a14640b784f70d5e03442628deb0169043631584e70ac20434080854109ee008428c418f89861aba0b7c62b09ce1584010865d0a82069c227921e823b019403086f08047006400084b300460f8441c8603023714ac2b281178c560212087c51901973c1c28940bf928a144a011c94f00320004259854f001e008a042cc670a31008e67089af09f21cb401184e7033a3d3403bc6ef1a85008e2b286030c56338414e89af09f21584344879317ca14ac399849b0fea1c3c28283cf0eda0fbc32940198002153c0078019004601dc27380110aca13dc29180850a32180c4a881a2810b148c2ae84b30aca15042ee8085129e25dc2b5812909f219f40538f1901fa0f941838f57086e02a411883cb0e1e1a242b086030c56179c28c8197070e23042978556810b17742a086890a46157425985650ac21cb437083e109f219f42aa80391eae2c843da80b10ad61494721903504e21c146704077804613dc00c8523000212cc2a7872d00ee0f843ff85551d3e17bc37590350d5e130c67087fd05760ad45a8808507b231e404486ce80ef26bc27c855d0aca1584396894f07ca338430a86030c2e0a74315875b0e6614ac37586f10d5e012c2d885af1d6a1ffc1df402b8a3215942b08513022e384442a40238032148c00084b30aca1cb403b84f90dc2410c4a785550966008c2ae8439036a11bc1f48f7b005501de2ae8565036a0064291854f001e000425985610712032c087894f1efa01dc67d84330bba1ffc27380110d12046c05f80b0823714940b78e4280ef0064291854f000212cc065855d0aca06d42b0807706b1043e2ae8da10ac9032e2ae85650f6a15541f08da1129d00ae3da856100560abc058402b8aba12cc0118c1a80331cac2ae80010966003c396802b09ee00645f684f88033146440d85270aba153c09480190ad6139c00886dd0d122ebc289811d0a8202962ee8381164100ae2a7872b0aba0004259859f0aca158439681b505ea0cd4011882107fe14640158033976615aa015c73f0e7a073c43f80430195008e08a855d099e0e34087856a8033277c019400f8002153c00c802b09ee046c2b58023014a15742b281b50966158400784390882253c37080770a461cfc42b865c801f0cd42cf855d071a15940da84b30ac2063c4a786e100ee148c398873f10420ffc0e7805510fe23a40658043001d063e2b281b50ac23dec1c681b51efa3a6c637846f07d202c2019ce3d0bde1bac01940a58a9e159400c855d005613dc0da80230236017c4a7807709f20c842a0856b000212cc2b080a505ea148c1f085550f6a063c1acc3f707f202c20c7c38d036a11bc220865d1efa063c45f875485eb13e40eecbed0ab9029627b855d0aca06d42b2877d0cbd01de297873d0a462d2c3014023805613dc00c855d023615ac1c68565036a0004288807709f2030c7be80230a6216b2011c55d17da008a03bc51100321fc400084b30a9e1cb4052872b0a56155429187350e6601da052c001096614443f9872d014a03063758d9a814b1ed4015851109ee00642ae811b0ad60e342b281b50fe600042b080a508de0abc7bd847305ea03046be80b08183215c63640a589ce00042598359042a0cd40158511023615ac00c855d0aca13dc2a78561086610e44a780c1014a148a060cb81027205dc0098492814b10fc21c87f30e7a168c2d380c1014a0164436886f11a2001c0ee843109790d6600084b30a221fcc167c72d0d4d046e00c855d0fe60004259872d02361cac37c82cf0a222fb427c821318ae1ada167c0010966046c395872d17660004259811b0e561be400c824b0aba00ac27b854f0e5a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a246098bb309f1028e31b85110b1a150439689df09f20c842f3870b0fe900ce2a7826b0a461cf439f8671129e029428885410ac21114100826b0a4615b41518671129e02942a0854f00660c6c3fa868f0d221c3437584450a22158439683d1079605a4357805909560d5c05185aa863700cc2a786710c410c4e6fe856a8067000405285110b16144c4a7854104d615b415180330ce20c4c3fe84e7088a17ec2ff80670de20c542b58b211bfa0de473b84f68627253c29185fb208e1a32186c1e90ad50abe1bf84f684d7253c2a080330002111439682a310860df433880a50a22153c2b0826b04020abc745426b8e5a000401982a3014a1444421837d0b1a09aa151c0330e9e0a8c00042018b1a268c3fa86910e1a21541e84033806613e44a78201050732442914201800208042fe420d976212ca100c0a50a2216344a7803309f232544a7855d006613e41f28541086a19c42a7870d079500ce00080330ada3f3c3a74033929e1cb410082831c7a083401942838ce2029428880010cae153c396872b0a56148c39a873313460a0c4ef84e705cf0c642fe42838a82253c2ae84350ce215842b58381060240bc14142018a82253c2ae84350ce2029428880010cae153c2b082130ad60e04100852b0e6a1ccc18083690446268c141c333130e3bac23989050222225c1ab80e923590806109856b129e0804106c6190ab908062a7894f0ce2084c10a8001063a0a0c2ae852307d60e0410685410402033c61480e7132a02d2141c5230e5a32ac2ae83810ad6150421a8561091a13043fe80670a26058c02c8c2901ea0d5c11183688403084c27b855d070215044a784350ce204be1b580f100fd0296000828305ce080405286eb1822401a052c20105ce04bc14180010e5a0294338830d042a401a186cbb30b96103c2088d78814b08043968283025e029417343058c3215aa052c4e70aba15045d980a50ad508062a78001050604bc173860d0a46157427c82610cfa1504190873f0d2a1584396843f1f1e364418d81ef03aa38f4273846f164205ac100889d10d90b9e000872b0c1a148a097c283000204bc151c72b12d6148a097c001025e0194803412f85461cb4141812f00020b9c35a82c1200d0b9e421854105ce13dc1bd82bf0d6a13e42b581ef1c362d22173c5b3016e042427c832106fe1ad40f7834c85471cb4141812f195614642a080010b92175c28984f70546164c2fc42a39be6139a14bc5d30a4504be2d7828300021cb414b812f09ce14642a0854f05ce0ab415142eb8866121c24181cb07850ab642182bf0df20c5c156804914ae0bac13442e7898a210c35682e7062e0ab43788a5705da347a173c4e70a82153c151c42d0ad504be26284c310861bac49881c30c1e401c2d886f11bb60c541b1804b091604bc1e1429780020a0c262860d0a4640dc82385d285070004306856c84f3144c12dcb0909ed082e6e6851283631be418b8ae70d5d056e83884c320e2150c2f188b902ee0834066400f86ba0d8410983c48003003c000852b010b079400cc0850ac9000600080190a22003c259872d0dd61abc25587fd0c9d051e2c5807f8ffa144a029c5650ac2144c00ec677111d003e00c8511001e0004259854f0e5a139c03f8387003a014c0b7810d0a46149c395815b061a31340a3415b8a22153c273816f09660e1c086852303621be42938a5706260a5c626815a836312cc0b2c6f91989056e41084b304c2084c8568b50828f1be452b87e505da0b9c1ec410d86de1554083c0e30e5e1824303882900ce0844141842881c71be407181510d5e150c37840e38df20a7c304860704b6148492680670ab20c4c4d940538e5a0004259800f003201fc1c3801d0a9e139c34480110a2205bc029810d0c3a182430380670422485c0d0872f04e20a1c05883d721420a7a058cf310d6a055c08985f5094644dc4174053800212cc007801900fe153c28884e702de007466984f908ce092c00885650a46047439e873f0e6215845aa82d700b221b435d88c5046215846848b890dd213c427785ad0cb6198c06186351279007600084b3001e006403f83870022139c288854f129e038c2a0801d020e1a2439680290fea268c22285650ac20df441c852b0e6a1ccc0298ceb079609e413d86bb06ea07444078165028d014e222872d0c12181c0338211034209c41e8816903a2223435d898104623faa00ec94f0a82092c34484b30aca1584396855d0ca2206c4d187f5005200741f183e5055e0fa441684f90c12181c2aa821300ce1ed421480b104e2390a00ec44519d60f2c0298279054609ec3998375003a203c0a3c6330ae6197a071c94f000212cc007801900fe0e1c125854f09ce1a2428885650ac20d94071855d0872268c3fa85910ca2206c0a383cb079a014c13c82a304f61ccc1fd801d114211c411a87b917f1051e1f183e5255a13e2029c59107960f3413c82a304f61aec1ba88b311f62244182875508e2014c0d6814681c7253c00084b3001e006403f83870a9e004407181078a461cac09385d281c71444273872d02de119c1b2824b0d1215941be88390a561cd43998b550b22163c1c78b8f09f206c413d871901c61124223815b0aa22d8c3dc81f081c71ebc1e5851d0c9a1cbc1f1845501c6041c777415b84160134470815a871f1a2431286350c66) (q (ReplayFast.packedGroup 6 0x1a0427343a58eee0b1641d82c519bd0ae63bc81c508160ae2162c311058a47021bfc5190e5a0dfc3af838e86ff0e9c1d2852b0a8213e41bf867d06f2153c04b83cf1946148a1e7c52b0af613dc3968b71084207143df82f1104a122a1e6cc930a450e9e2b2867d0e5a25ac1c740418c6e164c02042e188420b821d2c72d0ed20e3e40e8522870f146c3914199820a06fc92181990c9a0692199c839062e3c8c3b78b8b16ce0b820d9c6db0ad503ce1c183da801b003407981b30a561ffc28985190a9e0c7678384e6863730c42fe430d89ce0b8e6288518849f093c289417585c6003400884b309ce153c28c87730d1220040ba42b385661462171c7ff00190b7e32c87f481e700343ff800101e617f430685110b1a337c2a784e70d123cac4a782df0846325427c42df800203cc2fe860d0a2220dc2c682df0c2612ca16fc519187e1442169c58d05c61d4a156c58d0ac21d4c128894f02720f7a079c00d0ffe003400084e7055a003427385190a2203cc75f81a281e7153c04384e70a220044328856d001a00042fd828305a60b7c40086d101e50b7e10a88010d66452c28984ab016e2dda169c2f50a450ab62fc88010065093e75f8518849b32544a741e98a2217f42c6863d0b4506ce400800c820719e43f24087801a20040d98001010e14448038315001a18342b685f90e5a144c2c98637049a040c11f41b38002021c288800d0a3217e40f484e7100202fa0bacbaf0a25021e00081750bfa021c0e584f71baa3f3c27c4087800205d466f83150bfa163400680871086308c24584f9073e06ca11fc8430fda352433d82ac82eb00343ff856d010e0004006872d0a3220042a784e70d12144c11f81750df215ac12787830b11093e421824f128a0a0e2fd85ff00cd08fe42185830b0219ec22a8487062a08fc033417589ce144c42187ed0fc60c3c3d98175047f25142ff4087801a20040434133809208fc52b40878e5a000408180870266144c0c181e909ce00440ba82831e4a15b20bac8431a920c540ba806685071be40cb856a83d300042c088430e5a1e9416987e30dd615b2099c54f0cb21a240f484e68207144c099858b020504ce00085110266144416f894f000213e4306828285bf0004135c60b206d040e289800d00021cb408184f9083a0b7c823856d108617ec2a18637195609345cc87e3061e1eca081c513001a0004081894f206e1ffc27381758a323afc2fd4103866a144c1f1800d08aa09ac00088430e5a0f1c1918f250ada0c3427b81cb073e23dc6018315105e10bc081817503490c367d88d8d0df215aa135c001001a09ac2b68f251086337c335866705a60c542b482ad88aa121a135c00112d6003429182ad0dd6139c37c856b100209ac175c5190a9e1a24159c5890a250ab6006872d0002210c15987ff055a20bc18786670fd90ba6648894e856716042b487e2855b139c323864b00650936375824c8547210c1d2424d805a139a0f4c6eb1261028e2738033832a144a016cbef0a310036000872d0a8200cc006802d014625ac291872b03d2101c12681d18bf617fc4c581d0849b05a42a741e9805a0004019800d014625ac291872b1086150439684f9064202942fd85ff206e019c18a81d10dd61be4273856b04560bac1b441d1908635243f68383122106e629b853a82d31be418640f3990e144a074c82f02ae0f6a052c4f91086150401e837f0df20c5c27b8d4907061f7a051c00d000217f42b6402d80660004016856d1e561d3a016c541014619f4006854f014a14440008695005a17f4291402d89f20c842ae85610e7e1cf41308f8f1b22268c01680c510c9028e00685dd0aba153c01980a50a22150400085610e5a17f42b685230e5617ec2ff8f3700ce085471e836106b6139c05b83791042028c1ff87f300b21afc1b440a38e5a0004019800d0bfa148c395856d0aba153c05285110a8215840b48215058e38f413884e700221a245aa882106560cb41ff80590b561c6426583570a063bda006c033014a14442a080010cae153c2b0858d001a148c051855d03d21d3c29585dd01d213e466f8611042a2c948a540e98b1a27ac39987350642176c7c780fd0fea385c5e380bd03a2066c1a68357112e076412680f301d206e20f4c033001a148c795800082d30acc1848b50814700cc006852300021cb4206883b105900362a78541014a00cc1e385110b1a0234395873f014615ac151856100b222340f4816900021cb41568931030a27ac00684f705d2144c31b85e90bce0514385802885d324c440d8a2305d10036288856100190ba62298f450b061bdc30d42ad8a9e15041e3858d0ac21c0c27342a381461504151854f09ce074c2b542a382c61cac000816910860234019872d0dd624c40e182a305d2019a151c72b011a1cb42a18caa84d71cac0008843011a153c2b0872d0f06004437589310fca1f8c0c283150b06213c033816300b105a605180a50a22153c395808d00660f1c2ae83810bba157439f858d0a82158439681691042139c1ff8cab00b227ac255888d0b560a3421e8f008403318c27c40a38146144c3fe872b011a1be405285110b1a00cc1e380010a9e1cb4273816910860c5c5cc8a57206e389c15681c90c6105a639f85410ac2157441083ff00b2223438140a38e56023405285110a9e150439680a309ce) (ReplayFast.packedGroup 6 0x159428986370b2615841f386d3103a0b5c6bb80370e963972052c055003e07d401e867d06f20db43ef80a507a60e0c70486588123150427c83210416006e01e867d00aa0c5c27c801f03ea0de404880510a461ff40df836d003643b42c18131a06e0ba200dc5d10fbe0db418b87c70f42266c32584530262171c7a2908702fe006c3e78266837f0de433e803d03ea007c02a80910ffa139c02887070a320c5c27c8541037e048c36886f909660d0400f83cd0cfa0154028852309f207d4648894f1f0e040408980b5016e0344288863d0b590f3628a8722874b1e744b343418a46158416b86811e0a0d043a681fd0d410d0619086810fea32440f681cf068222c43ec879d06870a043c7434186822072091c31702461f9a1a0c6810daa1d2c3fa8d090add0b862298640837f014429187c70f4232440df894f070612041f1839a82470144291831709f214d409180630afe0ba418b83831ae61f1c3e989ba824714d471587d30e4502463fe84f905c2253c64881f5007a19f4291812300aa19f42918839129e00f418b801f03ea0de4048848b090606fc1a040918aca015433e85231072153c2738011010e15042b0801f07c60df422286890c561344675814101210d0641c915b08ca27a483042e180aa19f401e831706f20b845d2852285c3015433e822d810e20720d0c4d523b905c63fa92490b55031670480d680ab07d401e867d00aa03142b281239e4a0b82062c05502e2144429585190af6031400f81f5007a19f46708077096618a4711854f024630cc28941718a56031402a8519003e00f465486090c0e019c0b8854f012e4af403b84b282e319f401e85410a3213e465486090c0e019c2cf8321003e0bc406b894f088a05c413880770c7a16b41a183ca82e314642cf857b0a8213e4190801f007a19f40d0900b03de08443c184b30c5218f43dd86971c4a16b206bc28b21f20e0c2fa8e4a818b015428c852b0cfa139c1a0883b0aca0e94288881b09f215840fa81150a8200f4125867d08ce0f34022c7890db215ec8d3822d05b605c44578d09018a035c71484af008a13ea1e6c7890db21c1c0068c04874b146427386d90cfa07342a7800d0dfd05c63c486d9115e169c3f78c670c6a08ca06bc85301ae05c21a0c4e700aa14642a0801f0cfa0d041f18b67081a253c79285250a561e2436c85610aca15ec67591a7027a0df21a0c52b09ce1e2428c86d900aa13e42b081f50a8200f433e82e10aca15ec3dd800d102e2d5c28884b30c7a056468489348467342436286c30466230209ec6d9028204f40a1819b039e128468483750d16134c36140558a56007c01e834100aa1e0c04b878909ce1764166c6ef0e461abc29b8077200d01561a085230a3214ac1d28055198212ca02ac5230a5601543db881c80ab14ac1e685770ae2148c2a084f9064215840fa803d0cfa0de41eb8ca30736153c2008403059a073c02a8d0915f623843ec89ce87af14ac1e685770ae2150427c85231922253c0fa867d0ac2007c01e83790c760f5c18890070a220b341f48233103a208415e87490806066a1f4c58d0b7e1b22166c69505990f5e29183cf86fe14aa1e6c4f90a4632444a781f50cfa00f41bc83a106fd0e962a084f90a4607d433e83410a3214ac00f803d06f201c436c86490dbe0dfc166c5231922253c19085610e0e0e841cd881d0802100c3a3820300aa224c47084e7059a1ff428985930bce17a43fa849f0a161a4c039800380060512166c63700fd01c6648894f0396045412587bb001a1d0425983a1062201c4234882080e31eec0068c91129e1cc43a48747064215842338433070620842a484030336080c0e780550f82221c44988e110a60b3403883711c120a4c1d287230f52139c46d8afb0fb20dd428580a90bd90e9627e8fc5013e051407d85ed0b6e17aa188c31108120a2c92943a183960e1c1c18283081248f21c3c51b0ace0a0a1a0c5190a5613e40fa867d0aca15ec1a0866286ff328c2a7434f85ae066a1a2cc4b1f0e1c8c28d851509aa0e0c417903702a507de3c881f68683148c16b85650a4614ac2b0811508ce0c0c31a881d0e8e1d2449e4303803214aa178c7a9070d0abe157872285c320ec8e0831119bd0b2e391828f055f135403342a78daa1a7a11bc7fd09cd007e33e81f5003e00f41e68317171620e417041f58a820abc27c401f803e0dfc32484b30e5a19f40fa87ef046e0a9c09182c58c7a1a7a153c5190a5619f401e837f046e0a9c2b286490e5a025c60242a78ece0e9211bc1f50fde0dfc32484f909661cb41a0852283eb0dfc2ec867d003e0dfc32485190a8213e419084b30e5a1fd432c81230a2218f41a28c5c82c703dc07a804c803f19f4233803d049615041bf84b309f2144c1e686490a320c8429585610e5a07d41328163089a18fc07b83711f060b2c3c482371142227c16288b30f860c0c00f82a70d420d3c737867e85970dfc2958649079a1cb416287ba84cb15c47c041f58e5a1e4460287bd0aca0bc4165883b16624704408854e82c719f401e854106fe12cc27c8513079a192419085610e5a0de415e82c502c61fd42ca859707f607d43504163822a092c13288a3057a144c2b084670cb219fc3e28b070eca03d40b1862f079e0e842198370879f159433b8660858b19f428c852b007a15ec1628564874f))) (q (ReplayFast.packedGroup 6 0x486288858d0a3215742b082630f761ef462085710ad625b426784f7001e06a405b812109e616a2086c54f001a1924053c63907ad027e719856a812300ac048800d0a9e144c29585110a32162c6ee80a1013e1b6401740a18b161e1c27c855d0ac2006c2ee85410642246c4f58ee71d762fdc07e887302c63ba468c87be813f14ac28c8513005614442a7858b1bba003404884f90142006c04f40a18a561464289854f0f0e1ffc64384e6813f15742ee85410642246c4f580fd05aa058a048c06b137200ac209855d0a32144c295809701221b4436c86e512ca139c2b584d7255a277c0078b7102e62d6a048c5190a9e0c7428c85110b16153c6ee800d0ac226e42fe86371882097c8ff856b04c60bfc26b8e8309ed01be66f831b042a2572035c02b0966153c28c852b1e5e144201cc06f221e2d6a015c60d025a13e42ae80a100561d7c5ed85550072253c19183e50872180c1e582710e521c9470487cd031e1abc262834a80731834050802b17b6155409684f90aba01ac273803910021504190814f0ad61be41548c46807318342b2802b0c0602845ed855500d6139c28c89510a2500ae09684f90aba00342a78039129e0c8c01584e700221a2405387130fea1794301402b8ffa157401c894f087204b427c83e50646153c30686770baa0f2c13a827b0056180a01cc54f0a32183409680a107c215543b4806b09ce078c086809f012200e204fc21d09cd00e630680a107c215540358011001a153c27386890aca14643b4810d0e26078c09684f90df2063c662809f100215742b085dd0a823c6401c832104623aec21e410d8c1a028427381e30a9e043410ec56b0dba09020f1c5130cee2fbc2c9860282c30c941dd406b81421bac3b4818f1d3e17bc09687ff206a33840b0807705760ad43fe81e300d631e410e86ce8493171443b42178d0a0922064c15107b502861b38217025a180c050809190020242050c59f025a16d43068565100218ac2ae894f087213e41f285410592368463084d10142032421b847686cf085c4008217025a180c1b384b306ee173408a860d0aca13e428c88310aaa1d6400d85410bba0c841f68525206a338414580e90ffa0fbc36a84e687df387463d856b03de10a21f6c01b0aba13e42a0803906423aec2b0859f0e1204442c38851051e3e1c235809e86cf180c10b812d0c1a167c28c84b3001a153c32c856506ce045440084f90aba006c2a085dd06423aec38484b50a0215d429943778c1a159427b855d036a2e3210bc603042e0fb409683770eb2157427c85130966253c19183e50872373465b80e8842f0fb41bb8ce10516085c301860d025a146427c851309661594074859318c615043ff8ffd09cd0dde301812d0a3213e428984b30cb2164c1bb823c803f007c0ab87c686ef318c1bb43ed8c1a146429583eb8aca0fa633b8c6687cf14ac28c84b30ffe3c4427343d79ace12ca1e9cc410ad50f4613c8540835f2c2428941a9835206ba107c36104120d841078674825b18342b2855d025a3384211818909ee06d4301862b0cba15921c0c6491c4504b6306812d070215544ba412d870225d44d785410aba18343ac85650bba0d9c06e860319c2185c414812d0c560a742b5902f07a619c44a786190f3e402c391827107a23a5c838802a87a70a2c2868d3d0272137481343678c1a0d9a1c0c60d0a8215744d786590aca180c670862b0702144c6ab85931b9a13dc2f4867101ba04e42864381935e00342a784b306ce41c481684ab0ad6359c1b6c6e30a310d9e2ae85650c0618ac63684f686670e042ae41af835e0bfa064c28d01910b7e59e851085a70b4c13a805a84cf14446688518847f08fc0f4c60d03d108fe16f8f2b129e099c2738cdf0ee23a7c375807703de085415d82c10ad613e411f83230aba16945fa42df84ce139c66f87710c2220dc16f86eb16dd0b7e79585fd0c1a0b7a170c56b19de146216fc5110b1a19c438382de84cf1a242fe860d0a2216343fa8cdf0ee220dc20a8cdf129e0c8c27c8423105908ee88385128417388c2a741f5883a42fa0dfc689041504c6203836106ba0ea41f841238bf60a0c82383150eba2c9c24540e98b0e1c92052c7170e2a1e5c284406d80da2c1202ac40705e200f6625838301d1007e0a883cd1aea044a00dc1bf003604c433b851300aa150428c81230f06007c3cf80a509cd007e0918131007a19f402a831709f2007c0fa80870476139c37987a704ce20e42918c91103e253c1f182e084cf0c5c3f6853f1c5508ee09187830a3206fc00d81310cee144c0528540824714640df801b026219dc2898055003e150401e867d024608ec2738011014b136405285c08477021c34c838e8247015400f803d0cfa099c098867d00aa146400d86770a26007c0fa8541007a136409186d10df212cc11d85c0837f015401e83330df206fc199c055003e00f433e84b30cb21a042c3826789ce08064948722837f024400d8513007a015400f86af0d622f14255821100ce181461e8510826319f402a8379007a07d41b680911e4a148c27c85fb026102961b386ca8123006c33e803d03ea007c02a80910a4601442a780a50a26164c0bfc2010a810296291883900a20c5c32c86890df2139c65583331a921e2c29e4091803619f402a87b50a8213e40fa811508ce1a344a78091014a) (q (ReplayFast.packedGroup 6 0x15843b48335176615ac1998619205e30a465587fd0956144c33b8ee71a2e162c07a807a802f008c00c8541005614442ae806b00ba13e47c78321015615ac11584e701fa005a055c3210d2a038c029405d804600642a7854102d201ac2b2855d00ba13dc0928c6d078a189405541078b1a179c064850702c22242064c58d01910176304860700ce0854172805c81fb1fbc060c7690181038e0968769020d02ae3b480e28047008c053c02b014b144409d84b28047153c035802b00021964052801109ce144405587f302de12cc400802b0a2216442c587f300d615942ae856100321ed42ee854100463dcc02d8147022a043c27c801b01fa3c6418382310dda221c45a80fb035a029a087c5910ac21ed419a810f129e09d413d88590dda2d0435288e50daa12e43938026828f15043f9855d0ac213dc26781b506d20c1c05382310dda22d2055c0a50022139c25986590a9e01ac01580010a2202ac0b3802b00d61444000854f0cb212cc05284e7002202ac40084b3005615047b9856b0fea19c402d8413021e09c41ef8151221e083c24940ab8ac2144c33b816f188a32340558d931c0a016c38984db03c20a62052c02b0a22051c03580010a9e19640f287fd0d7212cc015851100d600643da817f09f215742b28e4d18c615843fa899f043a364c19384b1096e1dec0138161001217141ab86a111be23e445286e7014a169417d827306a208e4785825482ff144c25987f50ffe00ac28885410ce2273427b810f05c1059e400817e821f104c1d7911106b60364303913e8193169c0b3825080f70d5c38885a880df41f419c401980d615542b2852b003201bc08b812c80df01bc035855500322d5c0c1800b0056078a00cc07b0a5601ac00c407b80f6067c25984e703b600ac288852b00d615942ae806f0aaa18ac319863501fe13e4064894f0c0e182481a806f00d6155469c40c98d0210e419183e50fea163c2c8815917220f2c71d82d10f3101ee0ed852b00d615942ae806f0aaa01ec45586ef035101ee259802b0a2204ec0f5806b00de1c1c2aa807b021e15744a784391002061a03dc1e503d613e4259802b0a2214ac03585650aba01bc2898e4d0b1626f478b899f00f603242ee84390476253a064c7ab030a162c27c8561019208ec4a78e81192a399c73d8685007d08ee3d587a902ae116412040c989f215842a0801b0642318c75d849080f701bc2ae807b086610e4064894e80f701bc015851103d61ae411d84f9096614ac2ae807b05f211b41f2894f1a9e182404f41e580d607920edc06f00d615543c181db047d09061ac83da847f12cc01585110a56157403787830f121e440f5823f086610e44a7813b019108fe27c802b0a2214ac03d813b00de1c1c03585551002043c0c3407b89ce144c2c5899f0ffe01ea11dc4e7042f1ffc00d40c99a9e027c20b80c883d701bc03584b3005614442aa813b01fd078e21382c115b1076e3af8b5703061c9439182b71635043e3048607206a34e207fc6090c0e30e469c409583d620ba037c06b0aba1594295800d0a9e025c07f84e7021e16d402d8c7703c60d9410b88b7180a039444a80951912076c24b806e83c703fc273800d0a5601ac04b854f0056144408785b50d1215942b085410052078c10bc6d90a31078e3448c0501ca32244db8d090485043e087854e835306a42b540ff8ffa01ac04b800d0056144429585650aba158428986770b163c5c28c857b1bba1efc07f8660835338dc28c4173882620b2096c36f0c122dc2035c02b00d6085c28881a902e612cc0f1812d10023f3c27c894f09ce1a0411d41fd83fa1d4211ac54f0d1200342b082d2843b1fd419f86a4842f01ac0d4821702e705cc2fe42178a823f3c27c83210056144425981e309ce1a0459e85fc835301ac11f854e82e73f3c3ac88371e562d5c0d48cdd02e6337a0f1c7590f3e1c940d4c837166e20520b9c2c11c121ca4469834a82a71bcc0e0412d9e5601aa053c4731ef211ba03dc58b0aba15842ee854101fa3c6443a8c6301ea085a037c4df046a229c46c406b805601ac2ae807b0ebe01bc0538513025a253c21c815309f20c8c1f283cb04e2200439485410a6e10ec642415380de04b403d802b00d6306427485110bfa084c2c68c571cf904b6035807b13721d7c66f882902a5029e2738519128a17f2037c7fd00d601ec2ae802b0a221464289852b00de306437785c3187a12ac38d8cde80df17f4695806f187a1d7c25584ef09da39f4658897b0ad61c94180901e80f712cc01585110c72192428c812d09ce01ec27c85fd0d021634090407b896604b427386810a56029c01585110c7201ac03d85fd0b1a0a6c3fa407b882601ec66f8153851610aa096c7fd014d04863fa833f1685029e01585110c7200ac37d40a182a2019a04fcb07055d0246149815280d7153c048806b0056200433882e7046d024603580910a561e1c015855d001a146428885130b16377404f85190a263c1c27387ff0dde157401585110ce215040508cb315ea277c27b8545061502460158649001a029c288406b80560244006854f0a3214ac04b806b0bfa0484096854f012e14ac28c800d100213e4288858d0aba158400d85dd0a820c8418c836913d6098c5e38ebb05aa310472381ce82431464090812d8db208da090c4130aba00ac09092ad07a5) (ReplayFast.packedGroup 6 0x14432c802b005e015c28985110b16007400080511072132400480e8805f12cc017800100ae144c00e80510a9e1e4c059402b803a2f94000401d8056015c289800101e214442c5805d0a9e02642a0809f09ce00fc27c896b0642144c28886950ac200742b2409f80021a242a084c916aa334c19084f8813300bc000802b171e13e402e80970a9e003407885110d2a015c28986890132027c41d89b9129e0c8c16f409f8c6e14ac2b282d90e890266000802b171e13e402e80570a2603c4288858b12d6027c126405d81e200ac34a852b0002206c04c856501ea139c37785190c4e32a402e40f58056000404c80570cee03c428882e30a2503c601580570c0600642898637060503a62a080e909f100ae02b84b30056139c289852b1e221462015c7ff005501ee2b087f51b2e179a015c02b0aca12cc29586490a32082c2a0802b01e2045403d80f481fb058c49240fb8f223bb207ac5650a5614642bd80570c9212cc28985610496144431e80fb0b1632a407a805d129e3054428885f238903c6015854100ae144c27b80f101f61594490860281f7159402b8513137a1442015c6490056003432c860d058a12ca074c5130642394428840578002015c18b80e90ed21be4791801901f3000441c87691a92382a074c00100ae2f9407487fd00ae00044f084b30a32144404384e70daa2fa2074c05700a20002071c1c308ae1222067c00110720df43b88338813b0e0c2434057813a015c06740a9815212ca067c0e3012e003425980cf0aca14ac7dc851881c700040e6809d0a221ff425984e70d02000420e819f075249ec28c40cf819e027206cc4b309ce003413340cf800220ec25f409d8002033c4b580cf00020274067810d0c1a1442067c045012e00342b2852b0a321ff416c84e6815314ac1c08518808b02a402285650a56170c08b80c481532004022856b096614ac2a080a90157475427340a9808a170c2b2852b022e02a2022c80100f6144412587070aca13e400d85410ffa139c06780ab022a146429585610002119c40d80448157144405584f6819f14ac2738789064215942b084b3033e1a0423a805d129e11141b482310fea056472486bb084903261d581c501b204da058c0010756181c4d3409f8002113c47387ff02a2027c30e8b710672181c2f98211242e0a1c05840c58ebe000419c8607015d02ae06180ab17750306000841d12b203e423d83db221e342c19c40af81ae146c2b340ab83de267473e40a98c1201d2053cddf019e086403287290a3e145204fc001089e3782047c1f5000101ee0e6800080eb2c1c00082f10c0e035c033406b8002103407f86090c0e019c145904507be11ec71c405d800218243038b0700ce0a2c0624057800210747c9403f80ae0002015c09d000100664b58000802f2bec19487f4801731445a286c08013104c0b98b8b117205dc13e4001805601ac00c80010012005c005855d0aca1444315803f096616343ac85a30bce12ac27e86af0df20bca01fc58d09f215942b0803f129e0c8c3ff83a70fe900fe31583c70c5a22bc2c685a30962267c01f80c8802f0024035802b002e1a54005801b0ac215742b285110a8213e4315858d06422c4c6308c63111e303c0ef85e704a2127c054818b09d6222c07d400b8002005c00480190eb201ac015800b0aca1444315858d0bce13f46ae8b7f0d5d008e74885e6802f029c004c00100120064035802b0046005c27c894f00ea1be460c401780162ce46ae84d50a6e1c6c02e400980021c1c00c87b500d600ac40d85610aba159428884b3002e002427c807b0ffe139c34085190c72384436a8e4d0d4607f434f407b80d61df400b40098032000400b809f129e0d94259855d0f6a01ac01587ff09ce1a043be807b0a4a200427385110aca158428985df0b163dfc7fe8c8d06620cbc26d800911d215f43bf8661036a139c28885650ac2144c2ef858b1efe16f4198832f09c101ee00c8001002e027c035875918721824152806709ee0e641ad808f0a2a1aaa00bc4b3005614442ae801900021d6438385dd0a82005c27c801b0642008c4a783e50b4209c40748c85178e3aec67580290a2d008e303800100321d6400f807a802f005c1bc83330c0e30e43048c52802f00640008023129e12cc00b84e70d0219c42a085dd0056144403585650aba158438380ab182a163c2c8815d194a0c1c726823106ea224445689811cf60f2413f40ab80320004011894f0966005c27386810ce21504015851100d615942b086330c6a1fd4402815c813f1d6400f860700f740d41ef828b00bb182403340238eb2007c20983df0c12181c7ae4017803200043ac806b0f3e0bc475683cd0e4a135461c86090be217d404f82cb05120ad4142845d06c220bc06780af02f20692000c54f003201ac01580010a2215942ae85610046005c315858d00ba13e403d84e7002208d45aa862d020d01ee0158511002e163400c80c100450176288858d0aca18ac2a7805d09ce0044344823516aa004c4a7813908261f5438a405d8a2216340604017802e153c035802b0002144401186950ffe139c00888010d12144c33b858b17de323438984bb1879005e2ae801900461da434a806b002e253c338805d09f2006c02f83e5069207bc106405d8a9e00ac28880170ce2268c4a78023003215042ee806b0aba)))) (q (q (ReplayFast.packedGroup 6 0x139c28981170c6e144c2c9802c822f008c2fc801c80eb12cc0538075021f2ffc2a7407580021ff400e8023014e12cc2fc874b0e9a13e404788010a820f1c27387070966029c2b082d7074a0c8434080750fe90436300801f1e61008e0118046820f1e7c625872300a214d40a940ff801a2c0a023c2f5014d008e02380230c91024e4e08f05069d008e02380930a2619dc05380fd01ea008c4a740fd89661dcc27340478162024c28986770aca12cc00e804701ea253c053851300472074053872d001a00e43cf85930045011e27c80a709ce023c40e80a70e961d3439b800d078e1a042b082d7022222a4023854106420e9414087f50f1e21a2023c2d70e961d341e3859f00f6254402388208127024c05840f986da15aa049c4b301261dcc11b40f589f203c664880a680e701cc0d5841f0cbd024e00e84b3012608da075c2e9014d0006000838e81d300040ad40cf8002178a062c0010c3501f6000807c8183000432840b7800205ea058c0010bb102ae00085288153000429340a78002148a04fc0010c45024e00084f90a46158435c8093001a153c0088c910f5a1a0478282d703da22c404ecbf916f21c52049c00109f2148c2cf808f0106207400085230e961d341e387070ac20b5c410804706820472023c2031126073c468868101262bec3fa804712661f62049c18d067a0cec4ec8f4e8107020c00f83830a3a01aa047c001052d02363a681e68107180400f8de880f7180400f90dc80eb0c8434081cf03da1f64458834280df007c1ed866907061cbc035c51b053d01a63a6881f05561a8202ec84304d60afa02bc3dd008b210c3e387e30fca160402240518fc614d4391404d8e5a02343cf87250e4614d45d181c080731cb401c808c808b0c3c41740178b1a005a01fc001073500e63cf8344805f0c8408e401d8966007427386810a2213e428c863d0daa00bc00d84a912a900be27385ad0002148c017858f0daa33443a6874b03ae02f2017c6d5005d007e0a88d3b003d00be3408120803b1ff4289851909663154288401988160272004cbd305050006000800912d607a40044013870620bc0e1848480130074004808f09ee00740048001005e2f94103894f002615044d780190ce611142b58671070a04ba017c01d001226bc2a78565015200045f280098002007420e8009005e00e419c821506a500e6000802f00a2046a017c565003215ac006854f005e033c01f402f8a2216342b2802f129e153c00c856b002615042b0862b007214ac2668c150286050434786910bce020c2828227009900e6004800117fa0072017c0090a22159400e8959005e04e426680b1018100be000841d170209f423d8ba88013144400984b3001200bc33880451992139c3fe867700261444004800100a200bc4a785610a8200642b58565096614ac5df8039008a119c3398057022a0ce42d3865d053a05ac8f1807e80af150427b87fd094d0116000805100322efc295856b0a821fbc2c585130ffa139c3c48c68807316343158c151d2617a40a181410cfe21440fb87430f7a0bf4049402f8012007400c8001005e03fc0358825067218241d589610412029c5db402f803a14442b2858d164a00043158511026200ae09c8250801319642a7800d096614442b280190ad6004c2a08561003a00242958bbf012e00ac01786711816094c2b985790d42268c01481f3053100be00c8bbf0002107435081ef12c20d6c1b0910f170211ec674803902e500ae004852b0a22159400c856b0002007420e862b23fe3acc17e84b91fb60ab2004c5110026007406780090b1a1322004c001076220e4004401d803a159400c8001005600bc028875f0c06011431585130b26015c2e1402f805600742b280190ad6004c2a0800d0a9e00fc00c856b000206740e984e68057007427c80130a820c8400c856b00360004259802b00a2011428986030b261bf463186850d0e00ba02bc60319c2396c87c402f8a26164c28c8ddd01f900ae27c8659001a12cc00c856b06da0b7200ec01d0aca000401780510a56045c015402f8032057c2b2801d0a9e015c29580190ad600340174057800220e43b48056803b12cc28884f90aca00642b580130a82000400e8051008a14ac28986770b8601743048075015501762c58321195222bc03d8d26803b12cc32c800d0a2200642b58ced0a31004e009801d00020e5402e8001107201bc03481810a8e147a02ec001083a20e485f812a803b004c000801d019e2004289805d033a02660ca84e680bb004c00e88010ed2017465584ab0df50176009801d019e200427c800110721da402b894f064601742a781bf09cd0176000883900322d5c3e58b6680af344c000401d8002004c02884f909661964009800100a200642b581fb010e0db43504013802600740008b61042a3fec05b89af067230c428840138026153c0068565003215ac01fc52b005f303428c401389f2007400c80450056170c33b8513003a1a542b285610002113c473904502723384009888f0a2100ae00c80c50b85007600e801900023fec2598bbf0a561ffc273878903461a0405b8001083a00642b58229044a19bc89e802b217e180c27b80eb124900ae6168510803b12cc00c856b0a5613e41f38513008a30d42a7401980560064000801d00561da437c8f23062e03e2015c001003a) (q (ReplayFast.packedGroup 6 0x144427c8561014e1ed46488079015e253a02dc8430396300c2eb860b026a04dc41780db0b02157c3bc856280a700dc42184f9014e001400d801d01120ba201dc843062e001400d87df057e072c22a8af90b021be400e85d70abe3cb48764037808a001400d84f90a2600dc27b838b071215ac2ae803b00a62fc4288405389ce029c648894f01f2153c0068011103e016c1f1855a807713e400284e70036007425983890aba029c648894f00a6002a01bc0a705ea017402286770a26159427380050036146401d856b00be1b7401b854f0022321a01bc94f006e3144288403b89ce13642b280a70076153c0088f7f02aa144405a894e807713642b2803b1efe144202ec115008a19dc289856509ce13e42b080a7003a12cc2cf86810a321b5426c8f05047a017403d855d04c239340348bef16fa080c08887f30b2e21a40ea888108bd01ee2b2800500360d9423383910496017c4a7895100f5017604988c280a71a0403d859310420cdc3fa403b816a1be418b87570d36063c3588165098a449c06882110de23b7c14a803b0f8e09643ab87c70fcd011600280219002006a002c047008a03ac00284f909ee14445f88512800b021c010800500ba027402980e2810f011c002802100ba021c071c22d014d011607e80f300ba00840758045000a038c02583bf07a203d42f786eb0f4e175c7a881c70ef22cd403382bb0206047a071c05d004217bc071800481fb1ffc01040f380ba0014022802101d603cc3ff83d1108617bc07a82bf03061bc207ac5d70dd6012c5809007031e0d8c18f40f3800a017401087a710861bac8038b01111103ae3fe802189f2008408d40e38c1e1bc2066c0ff014d008602280a3000a139c27c808f008a01740108511019a375427b40cd805e0c642a787571dba09bc22980cc804301740028045011e210c27384f90ac2029c2e4804904d6038c2a7800d0022183c80380210ef20c5414e86891046016c389840304e2140428382c7039e05840f786ad1c360d32071d0070f8e0a3a066c64b038604147a281a50b0605dc06240498386210c3058a071b5900862e49007062a183c3bc80210fda1f946a48a57019a19ec72282ed00922004244925904d20f0a066d00701ea0d8c0c787ed1a9204043338b9f0b8d0116002805d008a023c37585f9019a191c0ab829f0bfe06e2066c6eb0f4e033441785ff05061de418487e50cf21f9a066c6eb0b02047c141409d90860a8c81b82be810f1bac4e9875707460eb2004c01f070e11640044045814e01142ae84f9011e001402e80e301fd011602284e709f2023c002805d015e153c00880cd0d1215ac15980af010e153c288809d09ee030c02d82710bfe0a0c2d38779214a1fcc63540e38eae0a0c145842b07c600fa057c7570bf602bc14140cd85461be481b85ff0ef2074204ec6431086072c7a285830b020a0c81b83830541020e42186f9062e038c01040458bf20012010c7570089001605384f900ba00140ee80a70106029c18b80210459020e029822c80b3016440e405393a625ec72040218dd61e7c096400580ba0084002805f014e13e40ee8511014e08b42b280a7129e158434a82d7103a20841f184010105001601080a7000a1574028c07d0017003440e40058a22029c27c805d011e08b418b80a709ce158437c869500161504190800500a2014a002c7b51baa0012028c75700a20f8c81b834903de150c35b4051803e01441ea851d0e5e08141c187a305dd002e2b285610d2a200428986770b16223c1928327187a23cc00540838f6a1c1c4a6852f0a62196c2d186250b1a014203ccbf10009014600f829f0a3603ca010c05d014e13e427380510ad6017c4a780210aba02a47d48541100203fc2898565083614643d084d908b22464086402180ba13e4028805f129e15ac27385650042144c33b80370a9e00440d340378ad61d5c28c89510dba3aa43c18605059500864a7856b09ce159427c8561014e146436e80210a9e021c008868921be13fc07e83470e2900862b5805d0a321b7423384f90ac2029c34a87b50e0e020c400862b0a820c84010881d16420b5c6bb8037089a112c4a687ef0a5e2d7412e4051814e02742ae80a901e2253c03c80ff00a213d203cc0a90aba029c07f86f90eae1a6c0c784c500f1027612584e70ac2029c34a87b501d60f1c066851301f2153c04380110d120b5c47e84ff01fa1c540cd88a911ea2de404e8b8909b21ba207cc0f909e9033607580a71002033411640fd85ae23f407e40d58c0a019a028c6f90eae1a6c3588051198a063c26282110f8e019c06a803a80f31be43ab80510de233143e3814d01aa01e2096c7570771045e302860100cd03d62e68d5506a9033618b86f90eae1a6c07a8cc5031e131410290370de2053406683db009211ec13640fd89fe044205ac44f073a1be415c8cc5031e449c06880b50d5e053426286f081f31be43ab869b198a063c26286f1029a437207ac7570361017607e802d004613e400e805d014e1574648894f025603fa02ec0230966007407c87ff0a8203d44a7805d0ffa09e408b40fd81fa00b2095c79f170904964d884f682430a3c23040998a2602642fc411b8aba2fb40534089889e072c305839f037901d604487a103f100b625980a7021e01d4058802309f20074016879f014e32445c2894e805b) (ReplayFast.packedGroup 6 0xef40024159975a00120abc3b3000905561bd8004817302e40024129825200120a9c71b00090536778800482933d240024147836e0012069c0d30009049e0938004828743440024141973a001209fcb05000904ee2fb800482730624002413791da001209ac149000902060408004804b277c002400980120092099c7e1000904c62868004825f3b54002412d827e001208fd1430009047672c8004823747b40024115a2960012086c5cb0009042e86980048213411c0024103a0e2001207fcfad000903f6004880681f73cdc00240f99c26001207bcf4b000903d6004886a81e7360400240f199a60012077c879000903ae5b6800481c70e5400240df81be001206ec0dd0009036e004839281af0d7400240c78012031a068c40f0009033620880048193101c00240c3842a001205ec213000902ee1d48004816f0e5c00240b5875e0012057c3ab00090286054801f1dba1064215872f0e420a7a04ec00501ba41c480384c51abd026627a806f800a101c0374097891e0012049c005039617dc79a85d10192263471a891480c3001408580611fa9023e0028213011e1d84698408f800a411c7c9408b96f6001202dc05b008e2cb2044c601010f1aa40024083800a33dc85f407b800a411c1e091c922b60bb44864079800a182c354403b800a3b5401d4067800a360482390d300ce377c18a82c3017638245964037800a3f54030803680e30014025801d0b9a41c480681990c023a5c0338b2d0f8e25fa034c0a90115017e7ea800480bb00141d585d715ad016e00286eb153901662f786eb00820352029d0bf0009011e002879f01020802022d00d000901066088004807f13143b080051bb61ad410984e8807b29f4002403b800a042c0328e3509aa401201bc005208e3862016c35b000900ae002860f200e019410a8779226616c4084402383760012010c005072a3604300810a803b00141d585cd15ad006e004882106be30c200bc00510860eac0914009866a0016023801700361ffc01184e70042005c002852b09f2029c01580090ad600742898519128a32444a7803b00d100ae00284e70042005c00d852b0396146436c801d0a2600ac2b585c30082187c2fd9036805700142958115002e006c1b284f90ac2029c233824b072201144614023800a02c2010c01700361ffc27380050a56159402f801d8042005e002852b09f215840538017003a1a54016808f078e00dc289863700461444651854f0056150419082d7000500ae31b802a804700b401b8513007a15ac047801d002e008c002852b09f2158405385190dca0b5c01f872b0a9e09948ff805905ee086c3ff8541064203dc226836a807f144c31b85930bce13f42b3900680071c1c2c686b9103a1d1c3a481ed04061fd4380889304a2179c3d5849f030a000c43b403d805a007434a80170046001429584f9014e1ffc2a080370a26164c31b8519007a129c27b803f0a22014c1bf403f876a164c19087f50c6e1584053881d1c0a30f43968d8f09de01c201ec005014e1e0c04b8c93059900b6002802d0a9e029c651852a806f1ff400b402d803a005c011808f0bf640dc01b83870079007600286490059005e002852b09f2158405384e700ba144400b85130b1603c44a7801d194618dc2a7881d007e1cb43a387490806179c015811109fa150426591dd0642152457d850a803b13e4002852b002e03c44a7851309ce02c4011851900d2144c28c852b09b21b643c4803b0ad617ec00e8c9d0a8100ee02d8282803b40dc00e828b0cc9005e002852b09ce13e400b856b0a320474053832104561bf416b8369089a029c2b0803f103a10043a3811103fe086a017c28300ca159c3b1851b01ad00ae01f83e30056418a00bc08f00ba0014058802309f2029c00b83cf0a2213dc061805b18620a0a00bc24b011e017428880050a56139c058802309f2029c017801700760f3a00bc0a70b1a0b5c2b0803f103a10043a387f5039e0764363801680bb008c02e809880ef069c2a740418f12136402086c901ce08841158e9d0a8101a6783854e80bb001429584e700ba06cc2b58023011e09ac27c802f1002401c2a0822b06d210cc69b84c680bb008c0478005016214ac053837f200e016e3b1831080471594002852b004614643fe83e880471594002852b09ce017c002805b0b8614ac27381b30ad61e2401186950aca13e42b080a7005e20042a0822b0dfa0da4219844d00d2144416b805d18ce18cc6e383b701dd01763c4822518d2309c751868b017a0172034c00509d237b435886af12f61314911405b800a14ac273856500b6017e2898d7b0a3101763c483b70f1204440e788d102e2342435d405b89f200bc002852b09ce092c3c4846710021504273852b0a321b642b2857b0ac2029c07d82d7184e07c41db885280a7401c3b18076808b309c751834e80770ed41d040378ec60a0a00ec0a121b900263c284f8800b001410b800500360de401b84f9001213dc1c583890ad6157418b8843003a020c15186f90266210c3bc80b70392115457c848a8013011428984f9014e00dc002801b007616942ae856b003a014c07f85110ac2029c3da8c9100f200244a74053819a1be43ab8812803b011401b8099003900ee0228513000a0de400d803700a600ec025805b09ce15ac28c86dd09b201745b1854e80bb))) (q (q (ReplayFast.packedGroup 6 0x1e0c01b8007024e15ac00d851309ce011406385190a821b7488f40458a26144433b82e2807700dc003875700361c8c27a84d501c600ec03080fe806f001c010801b814e001c01b801b0142002a016c02d0ad5006e01b855d129e006c01b855d129e001c0ac8801060900de053801300de002a009c007024e15ac27380130a9e00b6400822e8027029c2b0894f000e049c2b5869509ce1ed438388010a8219c4115844506d20e1427b8ea11d1a20744a68525015e00da004c007024e15ac1c288f109cd001e00980070a260024014c637061a1442009c0070012011400984e7096601c428984b30d0200b42b58197096600b40148783170900a6259855d0ad608a428980290ac900b6289855d0f6a00b404580b3014e144c2c9879b0f3a207441083ff014e158427b8513011a3a0c15e402d814e158428986370b2615947828c8d1c9a20847fe83fd083e30ca014c0a70b26323431b881d014e15843a689228013139c009855d008a002400f80070a26087c259401f82ae01f2004c045002612cc004802d00e10026053804500ce004c02280070a26002427b855d0aca355c2a080b7023a045a004c4b301ba04c428c801f0479001e0538561008a0f1c009855d09ce12cc340800909ee00a403a856b0dae25cc114838d00a614442c68c1d00f2001c21f822b00e6066c07682bc800f158405386810dae163403c8c1d045225cc039819b0222073c15e888d099618ec3fa8251031a02b407a800717fe142a03cc79b0aa61b0a029c4b309ce01d42b58053008a20042a08f730f062e140084075814e00a40298045014a002c08f900680e73da405340298052014e009855d001213dc2b281b5171a004c2ae8045004e024403e40278016029a004c561014e0114009855d09ce12cc3408053001215ac36b89730452009c2888c1d00e620042a08f730f0600443cd80750c760af47b4819a80eb1c04053407380a600a60398044804f15ac25984e701ba2004803860b0a82034409981151ee6377c21580108013014c02280130aba139c259808b00e6029c288858d100215041258681103a1d343a587f500520cac7b48009004e31d428c4073814e019e0ab800a80a70114009855d0966014c038807d01ba040c0ad854301f6033c6a5811480a7029c02280130aba12cc029806700fa043a033c56b09ce2004048854100223dca029c0a7002615740ad805080932dd405340458026030200dc0a7001a3d7a00bc94f16ea1572009c017014a12cc00b801b008a004c05184e7096615ac36b8049100202242a7401389ce004c006807904cd011600b80a5002e028c00d815509ee253c27388010a8219c422280790625006e0538561002e119c25984e700e201141e380530a222074782874d0035014e259868100ce1504029856b0dae31a43c180eb1926029a029c0c9017205043e38453027e06440774045802e02944a7801709ce1ed4029856b00e61504338866d239e164c27b8513020601142a180ce80e7029c2b5856509ce01cc27b8c4d027101ce053856109661b5c4a7862b0d0201d440e88210e9a1d2c1f183f50286073c11482250d8607bc3ec85531cf2366403940758ac2029c4a7862b09661e6c3ce80010e9a01cc24a882080e7029c2b084b30e9a1d2c750807301a9014e0538561129e12cc00b856508ce139c12580530a8219c433684450b36166440e8f051d422694046811111860d5c1188d8706e2036c08c8b8c80a7253c3da8801010e14940294071821e029a029c5610aca18ac25986810a26164c64687f51a4e138c5f7832f09b60d5c471857d1f4d005e0298075002e055c06c401780a6253c0668541017615ac27384b30dae01c400b8ed309ed02ee05d800d00ea139c25986810a3218f415340bb80a6210c05d8122819b014c27380c7002209dc25940c781c6210c0914089989e150203ac5f900a7158405384b309ce159402980750a220ac4289806f165901d602984b309ce019c2a080890ad61b5c0488071989e153a033c11b0192113c83180e900e9014e2b284e7129e014c2a08067014e158428884b30d02146431e86d519a22d747828c3f10420e943a6859107ea066c0e782bd10fe16b438e80c680cf014c3388541129e12cc27380890ad61b5c11591cf09ee019c289866d1fd616e45be4067814e02bc038405380a6144427385191002144c33b8c5080a7029c071808900a61804033405380a61804084403d81be00f201fc0fb019a00fa089c4d50ec2068479d829f0a1e044a070c0fb07b60f640a88f5c81431d5c76e801f02ae0284397829f0a7203ea002c0bd0df20014070877901be045209bc01f02ae1804054841b1e62116c3e340978b9204dc04b80c3200d057e00f806f20c613d2010c02109e9055e14180d102ad004e421814d019202ec0094157803e2c7c1414141851e03ac0ab80df1a7503ae147806d1f0e0e0c0ab80df0241035604682bc805b180400f80fb07be0f6c6ef810d06e600b2048c601003e03ec1ef828b01a901265e6804880af03240a0845301210126024805680eb03243328ddf0285004e07583170026072469d8074829b1144148814c81d33404077409d813a03a2032c0dd200e01940618114826304c408b40059766001202ac0550009048e091800480db01b4002415da55a0012007c00f000903a6074800482b7) (ReplayFast.packedGroup 6 0xc0400a8513002e11b41f18011021a146406190071dc2159200bc0010026001400887ff002e1d8471a80fb01c2054433483df170e1c7c14f4017800200143ff80150026312c28c80170bf603ec5a8828b0505004e00280c9002a144c0078541002618dc00c8511139a13dc0578c4901ad0066009800f0a820054289801b0009004e00080a7000a324c02a4005800e029c4a780090ad6003c2a080051f361572002c94f001e150433880090032007400985110b1a14643fa8005039602bc00a8513124a30c40738192800b00142b084450b1a004434a80090ad61c1c27b83851862168c7d7828d095a088c12440138002004402e8012803b000400c800f0a82253c00880090ad61ff428985f9135613dc00e87610ec6017a00ec01d00020044366872309aa14dc0a9805e803b2504008401b8236096a00cc001010a001a00bc3eb000d00563fe800080271ff413c400f8ffe0002004c0a7103a001c05380010e5a1d0401284b2800b1ae4000c001001e001c2b080a7000a144427387890a321b640098541001234243a487470aba3da408886bb00221cb405e86a6801f001c27380130a8215ac1158009066606cc2ae87891936303a002c0a7000a0f3c00280070022004c2a080090aba139c007856b0b9e06cc1998301045613a409a806301be04540f78256801f029c00780110252005405e80090aba401c30581531e7a3d7c08a894e802b14642b2800705b6139a007c0050022004c004872d001e173c00a8065007e13a41e28135031e034a00ac007000a00242ae856b0602139c3c481f0801f1cb400880bd02521ad400a80a70ac2001c00884c50a321d1c3a480130a82002427385f90b62003c08a83e3129e04f467540158022146409484f70aca001c00480350ab9004e00280a70022004c39580150ad633dc0ae4015814e001400380130e56139c3c48009116e1572009c0150aca005c28c801109ce200428989450025005600384e7002a146200bc009018100566bd81a2802717ec1c3845901c1004600280b08013001405383cf000a029c05885190012023c274813b002229942884011800e401c65485648013001c27385190db21e24004854f0d1200442b5801318d21502009c0070012153c28c84e71002032a008c005000e029c2b084e70a3200242a7872b0db203943448789016203c44a78c0b0aee26dc38985091a06397c0274009802613d400280110ad6004c05884e90276012c00a8009005e0534055872f0136044c04f817d02ee01ac00c4009800a001c053856109ce150411585190f1202c44a7800906f20e1427b809303e2159417b84a518cd005630281348027001400380b1002213a409d851909ce20042898d7b05061592008c0a70ac2001c00280b101e2146405e80230a220044273894f0a821e2436c8d0910e21aec05382cf103900460028007016202f428c84e71002042c28985fb1af61592004c541129e19c48e640078a56001605380070a22001400486eb00223eac289400b814e1c042884009800e144431e80110c9d001e00380050dd6010480380a70012001c00286eb00822074396802500d1002600280070dd600f42f7810902921504020805900be13dc00881ae800f002427b800b0022144c31b8593000e310c2a0400b8bf2002427b80050aca001c2a0800b0aba355c03f400b800e15042b2800909ee004428986f5014e002c00280390001002e009800b129e002427b80150aba001c2a08011228a144a00ac0050de60c5c3ff808110863fcc3f6858300f5002e00580138ad6253c00484f7000e15041c280111dfe144a005c0a70aca253c00484f70016157400384cf1cfd002e053805b000900260538b2d00160024095800480231ff40024009814e00240548011000a013440e40118116029c05a8009000a02a400580f907c6207c396810702e9002e05380170013029c0028009103a2084596872d07c61e7c01881468013029c0028047001a020a003c7ff000b139c00880050a22093c053800b0ac2005400980050012001c273875702b23b74400856b048e15042ee8333025a08ac28c86dd00361c8c3c187c706d206143f8832d0465006e273856b0a321b742a0822b06663dbc29b86b503de049452e85d10b8e041404a8100802b029c009855d000a0142009c01109ce00cc00984e70a9e001c093802c8027001c0088009000a004c4218757019200543e38453038604fc243814b0fa22f1406240159086053403681f9070611e409781208027029c2b084670a2216341e385650c5623cc40e88210cba05b407e4005814e002c00884e70a3202fc2738009000e00142b587570a321b74009855d002202744008541048a0f1409680970076053c3c180148027029c005801109ce00cc0048007000a15ac08d84f70eae146402184e70dba00ac400854104560e1400987c700ae3d8472b40138e4601b429a8383218203cc09040098182004400985130052253c024801109ce00cc4a78007100200742a0800909ed004601b80210022157400f80268023006c00384e7024e15ac00882eb006e03240af4011806e001c3c1801101321d5c07b82ca804300dc00d8513000e139c002856b008a01dc00380370036008409b84f4808b001c00d8021008900de4a78037009301242ae40458f0600442fc803b8152106a01bc0270076)) (q (ReplayFast.packedGroup 1 0xc0400a8513002e18dc00785410bba0ccc7758c71003214440058ea30f5609441018003030a224c19681448033001c009855d001e177400483330ad6) (ReplayFast.packedGroup 0 0x53881d001a029c0008561000e00141e380110d2a00242b580130aba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472537 : (runProg 6 (evenMask 217) (s2472537,get4 s2472537 0) p2472537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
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
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  intro h44 h58 h59 h60 h61 h63 h64 h100 h110 h122 h123 h127 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2472537 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u123 (R u121 Z3041 121) 123),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z868,Z4030,Z868,Z868⟩,Z1499,(R u110 Z2360 110)⟩,⟨⟨(R u71 Z309 71),Z3417,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1028 u5 5),(R Z4099 u60 60),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1634,(R u57 Z2490 57)⟩,⟨⟨Z504,Z3816,Z504,Z504⟩,Z1181,Z1860,(R Z2696 u100 100)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3961,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1380,Z2045,Z2805⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z4048,Z898,Z898⟩,Z1523,(R u110 Z2380 110)⟩,⟨⟨(R u1 Z370 1),Z3500,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z4117,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1661 u161 161),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3908,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1220 57),(R Z1901 u69 69),Z2742⟩,⟨⟨(R u71 Z730 71),Z3980,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1408,Z2126,Z2835⟩⟩,⟨⟨⟨Z141,Z3309,Z141,Z141⟩,⟨Z945,(R Z4065 u100 100),Z945,Z945⟩,(R u63 Z1543 63),Z2404⟩,⟨⟨Z434,Z3559,Z434,Z434⟩,⟨(R u70 Z1100 70),Z4135,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1725,Z2610⟩,⟨⟨Z596,Z3924,Z596,Z596⟩,Z1280,(R u70 Z1947 70),Z2764⟩,⟨⟨Z772,Z3996,Z772,Z772⟩,Z1424,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3352,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z995,Z4082,Z995,Z995⟩,(R Z1584 u127 127),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z468,Z3670,Z468,Z468⟩,⟨(R u71 Z1146 71),Z4154,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1769,Z2660⟩,⟨⟨(R Z631 u69 69),Z3945,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1997 71),Z2785⟩,⟨⟨(R u1 Z809 1),Z4012,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R Z1480 u89 89) u125 125),(R Z2275 u100 100),Z2904⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u123 Z3085 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z876,Z4035,Z876,Z876⟩,Z1509,(R u110 Z2365 110)⟩,⟨⟨(R u71 Z313 71),Z3425,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,(R Z4104 u100 100),Z1037,Z1037⟩,Z1638,(R u57 Z2499 57)⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,Z1193,(R Z1874 u5 5),Z2703⟩,⟨⟨(R u7 Z691 7),Z3965,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1387,(R Z2063 u100 100),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u110 Z3200 110),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z4052,Z905,Z905⟩,Z1529,Z2384⟩,⟨⟨(R u1 Z379 1),Z3517,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z4121,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1687 u105 105) u113 113),Z2579⟩,⟨⟨Z566,Z3912,Z566,Z566⟩,(R u57 Z1229 57),(R u6 Z1912 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z745,Z3984,Z745,Z745⟩,Z1412,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2844⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3314 u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z950,Z4069,Z950,Z950⟩,(R u63 Z1550 63),Z2413⟩,⟨⟨Z443,Z3602,Z443,Z443⟩,⟨Z1110,Z4140,Z1110,Z1110⟩,(R Z1742 u100 100),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z607,Z3928,Z607,Z607⟩,(R (R Z1291 u58 58) u154 154),Z1958,Z2768⟩,⟨⟨Z781,Z4000,Z781,Z781⟩,(R Z1449 u157 157),Z2250,Z2888⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3375,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z4086,Z1000,Z1000⟩,Z1599,(R u110 Z2464 110)⟩,⟨⟨Z477,Z3696,Z477,Z477⟩,⟨(R u71 Z1153 71),(R Z4159 u60 60),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1796 u100 100),(R Z2673 u60 60)⟩,⟨⟨(R u6 Z641 6),Z3949,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z2004 71),Z2790⟩,⟨⟨(R u65 Z824 65),Z4018,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1484,(R (R (R Z2299 u46 46) u61 61) u173 173),Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3095,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z4039,Z884,Z884⟩,Z1513,(R u110 Z2369 110)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3445,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,(R Z4108 u100 100),Z1045,Z1045⟩,(R u1 Z1647 1),(R u57 Z2506 57)⟩,⟨⟨Z525,Z3900,Z525,Z525⟩,Z1200,Z1881,Z2719⟩,⟨⟨(R u71 Z714 71),Z3969,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1400 u60 60),(R u57 Z2074 57),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3301,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z913,Z4056,Z913,Z913⟩,Z1533,Z2389⟩,⟨⟨(R u65 Z399 65),Z3524,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1079 u150 150),Z4126,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1701,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z576,(R Z3916 u100 100),Z576,Z576⟩,(R u57 Z1235 57),(R u6 Z1924 6),Z2755⟩,⟨⟨Z752,Z3988,Z752,Z752⟩,Z1416,(R u110 Z2161 110),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3319,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z962,Z4073,Z962,Z962⟩,Z1562,(R Z2432 u127 127)⟩,⟨⟨Z451,Z3635,Z451,Z451⟩,⟨(R u7 Z1122 7),(R Z4144 u60 60),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1748,Z2647⟩,⟨⟨Z616,Z3932,Z616,Z616⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1971 7),Z2777⟩,⟨⟨Z791,Z4004,Z791,Z791⟩,(R (R Z1454 u61 61) u157 157),Z2256,Z2892⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3382,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z4091,Z1004,Z1004⟩,(R (R Z1611 u64 64) u160 160),Z2470⟩,⟨⟨Z484,Z3773,Z484,Z484⟩,⟨Z1163,(R Z4165 u60 60),Z1163,Z1163⟩,Z1805,Z2678⟩,⟨⟨(R u70 Z661 70),Z3953,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1348 u59 59) u155 155),Z2017,Z2794⟩,⟨⟨Z847,Z4022,Z847,Z847⟩,Z1488,(R u110 Z2304 110),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3104 u122 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z4043,Z894,Z894⟩,Z1518,(R u110 Z2376 110)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3472,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1055 u69 69),Z4113,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1655 1),Z2548⟩,⟨⟨Z533,Z3904,Z533,Z533⟩,Z1210,Z1890,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u71 Z723 71),(R Z3973 u60 60),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1404,(R u57 Z2081 57),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3305,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z924,(R Z4060 u60 60),Z924,Z924⟩,(R u63 Z1538 63),(R u63 Z2396 63)⟩,⟨⟨Z424,Z3548,Z424,Z424⟩,⟨(R u70 Z1093 70),Z4130,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1710,Z2594⟩,⟨⟨Z580,Z3920,Z580,Z580⟩,Z1272,(R u110 (R u70 Z1940 70) 110),Z2759⟩,⟨⟨Z761,(R Z3992 u100 100),Z761,Z761⟩,Z1420,Z2185,Z2872⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3325,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z975 u148 148),(R Z4078 u100 100),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1571,Z2444⟩,⟨⟨Z459,Z3651,Z459,Z459⟩,⟨(R Z1132 u151 151),Z4149,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1754,Z2653⟩,⟨⟨Z625,Z3936,Z625,Z625⟩,Z1312,(R u71 Z1988 71),Z2781⟩,⟨⟨(R u1 Z802 1),Z4008,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1476 u89 89) u125 125),Z2265,Z2898⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3390,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1019,Z4095,Z1019,Z1019⟩,Z1618,(R u110 Z2475 110)⟩,⟨⟨Z495,Z3800,Z495,Z495⟩,Z1172,(R (R Z1824 u44 44) u164 164),Z2686⟩,⟨⟨(R u70 Z670 70),Z3957,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1375,Z2025,Z2801⟩,⟨⟨Z858,Z4026,Z858,Z858⟩,Z1493,(R u110 Z2356 110),(R u123 (R u121 Z3028 121) 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R u123 Z3050 123) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z872,Z4032,Z872,Z872⟩,Z1500,(R u110 Z2361 110)⟩,⟨⟨(R u71 Z310 71),Z3420,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z4100,Z1032,Z1032⟩,Z1635,(R u57 Z2493 57)⟩,⟨⟨Z506,Z3817,Z506,Z506⟩,Z1184,Z1864,(R Z2697 u100 100)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3962,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1381,Z2051,Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R Z3183 u46 46) u58 58) u61 61) u190 190),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z900,Z4049,Z900,Z900⟩,Z1525,(R u110 Z2381 110)⟩,⟨⟨(R u1 Z373 1),Z3501,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z4118,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1670 65),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z554,Z3909,Z554,Z554⟩,(R u57 Z1223 57),(R Z1902 u69 69),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z732 71),Z3981,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1409,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z2836⟩⟩,⟨⟨⟨Z161,Z3310,Z161,Z161⟩,⟨Z947,Z4066,Z947,Z947⟩,(R u63 Z1544 63),Z2409⟩,⟨⟨Z437,Z3582,Z437,Z437⟩,⟨(R u70 Z1102 70),Z4136,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1727,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z599,Z3925,Z599,Z599⟩,Z1281,(R u110 (R u70 Z1949 70) 110),Z2765⟩,⟨⟨Z775,Z3997,Z775,Z775⟩,Z1425,(R (R Z2196 u59 59) u171 171),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3359,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z996,Z4083,Z996,Z996⟩,(R Z1585 u127 127),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z469,Z3689,Z469,Z469⟩,⟨(R u71 Z1148 71),(R Z4155 u60 60),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1783,Z2663⟩,⟨⟨Z633,Z3946,Z633,Z633⟩,(R Z1321 u122 122),(R u71 Z1999 71),Z2786⟩,⟨⟨(R u1 Z811 1),Z4015,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1481,Z2276,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u123 Z3086 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,(R Z4036 u100 100),Z878,Z878⟩,Z1510,(R u110 Z2366 110)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3427,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,(R Z4105 u100 100),Z1039,Z1039⟩,Z1639,(R u57 Z2502 57)⟩,⟨⟨Z513,Z3868,Z513,Z513⟩,Z1194,(R Z1875 u5 5),Z2706⟩,⟨⟨(R u7 Z697 7),Z3966,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1389,(R u57 Z2067 57),Z2812⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u110 Z3204 110),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z907,Z4053,Z907,Z907⟩,Z1530,(R u63 Z2385 63)⟩,⟨⟨(R u1 Z382 1),Z3519,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1074 6),Z4123,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1693,Z2580⟩,⟨⟨Z569,Z3913,Z569,Z569⟩,(R u57 Z1231 57),(R u6 Z1915 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z746,Z3985,Z746,Z746⟩,Z1413,(R (R (R Z2142 u46 46) u58 58) u170 170),Z2845⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3315 u127 127),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z951,Z4070,Z951,Z951⟩,(R u63 Z1552 63),Z2415⟩,⟨⟨Z446,Z3613,Z446,Z446⟩,⟨(R u7 Z1113 7),Z4141,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1744,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z609,Z3929,Z609,Z609⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1962 7),Z2770⟩,⟨⟨Z784,Z4001,Z784,Z784⟩,(R (R Z1450 u61 61) u157 157),Z2252,Z2889⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3376,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,(R Z4087 u60 60),Z1001,Z1001⟩,Z1604,(R u110 Z2465 110)⟩,⟨⟨Z478,Z3703,Z478,Z478⟩,⟨(R u71 Z1155 71),Z4160,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1797 u100 100),Z2674⟩,⟨⟨(R u6 Z644 6),Z3950,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1345 u59 59) u155 155),Z2005,Z2791⟩,⟨⟨(R u65 Z830 65),Z4019,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1485,(R (R (R Z2300 u46 46) u61 61) u173 173),Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3096,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z886,Z4040,Z886,Z886⟩,Z1514,(R u110 Z2371 110)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3446,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,(R Z4109 u100 100),Z1048,Z1048⟩,(R u1 Z1649 1),Z2511⟩,⟨⟨Z526,Z3901,Z526,Z526⟩,Z1202,Z1884,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u71 Z717 71),Z3970,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1401 u60 60),(R u57 Z2076 57),(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3302,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z916,Z4057,Z916,Z916⟩,Z1534,(R u63 Z2390 63)⟩,⟨⟨(R u65 Z405 65),Z3545,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z4127,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1704,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z577,Z3917,Z577,Z577⟩,Z1237,(R (R Z1926 u46 46) u166 166),Z2756⟩,⟨⟨Z755,Z3989,Z755,Z755⟩,Z1417,(R (R Z2167 u105 105) u122 122),(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3320,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z964,(R Z4074 u60 60),Z964,Z964⟩,Z1563,(R Z2433 u127 127)⟩,⟨⟨Z453,Z3641,Z453,Z453⟩,⟨(R u7 Z1127 7),Z4145,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1749,Z2648⟩,⟨⟨Z618,(R Z3933 u60 60),Z618,Z618⟩,Z1306,(R u7 Z1976 7),Z2778⟩,⟨⟨Z792,Z4005,Z792,Z792⟩,Z1456,Z2259,Z2893⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3384,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1008,Z4092,Z1008,Z1008⟩,(R (R Z1612 u64 64) u160 160),Z2471⟩,⟨⟨Z486,Z3774,Z486,Z486⟩,Z1164,Z1812,Z2680⟩,⟨⟨(R u70 Z664 70),Z3954,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u123 Z1355 123),Z2019,Z2796⟩,⟨⟨Z849,Z4023,Z849,Z849⟩,Z1490,(R u110 Z2306 110),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3158,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,Z4044,Z895,Z895⟩,Z1519,(R u110 Z2377 110)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3488,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1056 u69 69),Z4114,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1656 1),Z2551⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3905,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1212,Z1892,Z2729⟩,⟨⟨(R u71 Z726 71),(R Z3974 u60 60),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1405,(R u57 Z2083 57),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3306,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z925,Z4061,Z925,Z925⟩,Z1539,(R u63 Z2398 63)⟩,⟨⟨Z425,Z3550,Z425,Z425⟩,⟨(R u70 Z1095 70),Z4132,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1715,Z2597⟩,⟨⟨Z583,Z3921,Z583,Z583⟩,Z1274,(R u70 Z1941 70),Z2760⟩,⟨⟨Z768,Z3993,Z768,Z768⟩,Z1421,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3327,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z976 u148 148),Z4079,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1572,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z460,Z3661,Z460,Z460⟩,⟨(R u71 Z1139 71),(R Z4150 u60 60),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1760,Z2654⟩,⟨⟨(R Z627 u69 69),Z3940,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1991 71),Z2782⟩,⟨⟨(R u1 Z804 1),(R Z4009 u60 60),(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1477 u89 89) u125 125),Z2268,Z2900⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3412,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1022,Z4096,Z1022,Z1022⟩,Z1620,(R u110 Z2476 110)⟩,⟨⟨Z496,Z3810,Z496,Z496⟩,Z1174,(R (R Z1825 u44 44) u164 164),Z2688⟩,⟨⟨(R u70 Z673 70),Z3958,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1376,Z2028,Z2802⟩,⟨⟨Z860,Z4027,Z860,Z860⟩,Z1494,(R u110 Z2357 110),(R u123 (R u121 Z3029 121) 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u123 Z3083 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,Z4033,Z873,Z873⟩,Z1502,(R u110 Z2362 110)⟩,⟨⟨(R u71 Z311 71),Z3422,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,(R Z4102 u100 100),Z1034,Z1034⟩,Z1636,(R u57 Z2496 57)⟩,⟨⟨Z507,Z3823,Z507,Z507⟩,Z1186,Z1866,(R Z2698 u100 100)⟩,⟨⟨Z686,Z3963,Z686,Z686⟩,Z1383,(R Z2059 u100 100),Z2807⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u110 Z3198 110),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z902,Z4050,Z902,Z902⟩,Z1526,Z2382⟩,⟨⟨(R u1 Z376 1),Z3505,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z4119,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1673 65),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z556,Z3910,Z556,Z556⟩,(R u57 Z1225 57),Z1905,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z735,Z3982,Z735,Z735⟩,Z1410,(R (R (R Z2139 u44 44) u46 46) u170 170),Z2838⟩⟩,⟨⟨⟨Z162,(R Z3311 u127 127),Z162,Z162⟩,⟨Z948,Z4067,Z948,Z948⟩,(R u63 Z1547 63),Z2410⟩,⟨⟨Z440,Z3583,Z440,Z440⟩,⟨(R u70 Z1103 70),(R Z4137 u60 60),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1736,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z601 u5 5),Z3926,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1283,(R u70 Z1950 70),Z2766⟩,⟨⟨Z777,Z3998,Z777,Z777⟩,Z1426,(R u123 Z2215 123),Z2886⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3372,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z4084,Z998,Z998⟩,(R Z1586 u127 127),(R u110 Z2462 110)⟩,⟨⟨Z472,Z3690,Z472,Z472⟩,⟨(R u71 Z1150 71),Z4156,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1794 u100 100),Z2666⟩,⟨⟨(R u6 Z635 6),Z3947,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1322,(R u71 Z2000 71),Z2787⟩,⟨⟨(R Z814 u145 145),Z4016,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1482,Z2294,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u123 Z3087 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,Z4037,Z880,Z880⟩,Z1511,(R u110 Z2367 110)⟩,⟨⟨Z315,Z3441,Z315,Z315⟩,⟨Z1041,(R Z4106 u100 100),Z1041,Z1041⟩,Z1640,(R u57 Z2503 57)⟩,⟨⟨Z516,Z3896,Z516,Z516⟩,Z1196,(R Z1876 u5 5),Z2707⟩,⟨⟨(R u7 Z701 7),Z3967,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1392,(R u57 Z2070 57),Z2813⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3206 u122 122) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z909,Z4054,Z909,Z909⟩,Z1531,Z2386⟩,⟨⟨(R u1 Z385 1),Z3521,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1076 6),Z4124,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1695,Z2583⟩,⟨⟨Z574,Z3914,Z574,Z574⟩,(R u57 Z1232 57),(R u6 Z1918 6),Z2753⟩,⟨⟨Z749,Z3986,Z749,Z749⟩,Z1414,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3317,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z952,Z4071,Z952,Z952⟩,(R u63 Z1553 63),Z2419⟩,⟨⟨Z448,Z3632,Z448,Z448⟩,⟨(R u7 Z1116 7),Z4142,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1745 u100 100),(R u123 Z2625 123)⟩,⟨⟨Z612,Z3930,Z612,Z612⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1965 7),Z2771⟩,⟨⟨Z787,Z4002,Z787,Z787⟩,(R (R Z1451 u61 61) u157 157),Z2253,Z2890⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3378,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z4088,Z1002,Z1002⟩,(R (R Z1609 u64 64) u160 160),Z2466⟩,⟨⟨Z480,Z3754,Z480,Z480⟩,⟨(R u71 Z1156 71),(R Z4162 u60 60),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1800,Z2675⟩,⟨⟨(R u6 Z647 6),Z3951,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1346 u59 59) u155 155),Z2011,Z2792⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4020 u100 100),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1486,(R (R (R Z2301 u46 46) u61 61) u173 173),Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3097,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z889,Z4041,Z889,Z889⟩,Z1516,(R u110 Z2372 110)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3469,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),(R (R Z4110 u60 60) u100 100),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1650 1),Z2541⟩,⟨⟨Z527,Z3902,Z527,Z527⟩,Z1204,Z1886,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u71 Z720 71),Z3971,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1402,(R u57 Z2078 57),Z2819⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3303,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z919,Z4058,Z919,Z919⟩,Z1535,(R u63 Z2392 63)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3546,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1089 70),Z4128,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1705,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z578,Z3918,Z578,Z578⟩,Z1269,(R u70 Z1935 70),Z2757⟩,⟨⟨Z758,Z3990,Z758,Z758⟩,Z1418,Z2170,Z2859⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3321,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z972 u148 148),Z4075,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1565,(R Z2434 u127 127)⟩,⟨⟨Z454,Z3642,Z454,Z454⟩,⟨(R u7 Z1129 7),Z4147,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1751,Z2650⟩,⟨⟨Z619,(R Z3934 u60 60),Z619,Z619⟩,Z1307,(R u7 Z1978 7),Z2779⟩,⟨⟨(R u1 Z795 1),Z4006,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1457,Z2261,Z2896⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3385,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1013,Z4093,Z1013,Z1013⟩,(R (R Z1613 u64 64) u160 160),(R u110 Z2472 110)⟩,⟨⟨Z490,Z3794,Z490,Z490⟩,Z1168,(R (R Z1820 u44 44) u164 164),Z2682⟩,⟨⟨(R u70 Z667 70),(R Z3955 u100 100),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u123 Z1357 123),Z2022,Z2797⟩,⟨⟨Z854,Z4024,Z854,Z854⟩,Z1491,(R u110 Z2311 110),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z896,(R Z4045 u60 60),Z896,Z896⟩,Z1520,(R u110 Z2378 110)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3491,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,Z4115,Z1057,Z1057⟩,(R u1 Z1658 1),Z2554⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3906,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1213,Z1895,Z2730⟩,⟨⟨(R u71 Z727 71),Z3975,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1406,Z2086,(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3307,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z926,Z4063,Z926,Z926⟩,Z1540,(R u63 Z2399 63)⟩,⟨⟨Z431,Z3553,Z431,Z431⟩,⟨(R u70 Z1097 70),Z4133,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1716,Z2598⟩,⟨⟨Z590,Z3922,Z590,Z590⟩,Z1275,(R u70 Z1944 70),Z2761⟩,⟨⟨Z769,Z3994,Z769,Z769⟩,Z1422,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3328,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z977 u148 148),Z4080,(R Z977 u148 148),(R Z977 u148 148)⟩,(R Z1582 u127 127),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z463,Z3663,Z463,Z463⟩,⟨(R u71 Z1142 71),Z4151,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1763,Z2657⟩,⟨⟨(R Z628 u69 69),Z3941,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1993 71),Z2783⟩,⟨⟨(R u1 Z806 1),(R Z4010 u60 60),(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1478 u125 125),(R Z2270 u100 100),Z2902⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3413,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1025 u5 5),Z4097,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1622,Z2479⟩,⟨⟨Z501,Z3811,Z501,Z501⟩,Z1176,Z1852,Z2691⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3959,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1377,Z2034,Z2803⟩,⟨⟨Z863,Z4028,Z863,Z863⟩,Z1496,(R u110 Z2358 110),(R u123 (R u121 Z3039 121) 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u123 Z3084 123),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,Z4034,Z875,Z875⟩,Z1508,(R u110 Z2363 110)⟩,⟨⟨(R u71 Z312 71),Z3424,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,(R Z4103 u100 100),Z1035,Z1035⟩,Z1637,(R u57 Z2497 57)⟩,⟨⟨Z510,Z3854,Z510,Z510⟩,Z1191,Z1869,Z2700⟩,⟨⟨(R u7 Z688 7),Z3964,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1386,(R Z2060 u100 100),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3199,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z903,(R Z4051 u100 100),Z903,Z903⟩,Z1528,Z2383⟩,⟨⟨(R u1 Z377 1),Z3506,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1071 6),(R Z4120 u60 60),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1679 65),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z564,Z3911,Z564,Z564⟩,(R u57 Z1226 57),(R u6 Z1909 6),(R Z2750 u125 125)⟩,⟨⟨Z739,Z3983,Z739,Z739⟩,Z1411,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z2839⟩⟩,⟨⟨⟨Z163,(R Z3313 u127 127),Z163,Z163⟩,⟨Z949,Z4068,Z949,Z949⟩,(R u63 Z1549 63),Z2412⟩,⟨⟨Z442,Z3587,Z442,Z442⟩,⟨Z1105,Z4138,Z1105,Z1105⟩,(R Z1741 u100 100),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z602 u5 5),Z3927,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1286,(R u110 (R u70 Z1951 70) 110),Z2767⟩,⟨⟨Z778,Z3999,Z778,Z778⟩,Z1428,(R Z2218 u105 105),Z2887⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3373,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z4085,Z999,Z999⟩,Z1587,(R u110 Z2463 110)⟩,⟨⟨Z474,Z3694,Z474,Z474⟩,⟨(R u71 Z1152 71),Z4158,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1795 u100 100),(R Z2672 u60 60)⟩,⟨⟨(R u6 Z638 6),Z3948,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1330,(R u71 Z2003 71),Z2788⟩,⟨⟨(R u65 Z821 65),Z4017,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1483,(R (R (R Z2297 u46 46) u61 61) u173 173),Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u123 Z3088 123),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z4038,Z882,Z882⟩,Z1512,(R u110 Z2368 110)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3443,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,(R Z4107 u100 100),Z1043,Z1043⟩,(R u1 Z1644 1),(R u57 Z2505 57)⟩,⟨⟨Z524,Z3897,Z524,Z524⟩,Z1198,Z1879,Z2710⟩,⟨⟨(R u7 Z706 7),Z3968,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1399 u60 60),(R u57 Z2072 57),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u63 Z3231 63),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z911,Z4055,Z911,Z911⟩,Z1532,(R u63 Z2388 63)⟩,⟨⟨(R u65 Z396 65),Z3522,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z4125,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1698,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z575,(R Z3915 u100 100),Z575,Z575⟩,(R u57 Z1234 57),(R u6 Z1921 6),Z2754⟩,⟨⟨Z751,Z3987,Z751,Z751⟩,Z1415,(R u110 Z2154 110),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3318,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z955,Z4072,Z955,Z955⟩,Z1561,Z2421⟩,⟨⟨Z450,Z3633,Z450,Z450⟩,⟨(R u7 Z1118 7),Z4143,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1746,(R Z2643 u113 113)⟩,⟨⟨Z613,Z3931,Z613,Z613⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1967 7),Z2776⟩,⟨⟨Z789,Z4003,Z789,Z789⟩,(R (R Z1453 u61 61) u157 157),Z2255,Z2891⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3380,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1003,(R Z4090 u100 100),Z1003,Z1003⟩,(R (R Z1610 u64 64) u160 160),Z2468⟩,⟨⟨Z481,Z3756,Z481,Z481⟩,⟨Z1158,Z4163,Z1158,Z1158⟩,Z1802,Z2677⟩,⟨⟨(R u6 Z650 6),Z3952,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1347 u59 59) u155 155),Z2016,Z2793⟩,⟨⟨Z845,Z4021,Z845,Z845⟩,Z1487,(R (R Z2302 u61 61) u173 173),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3098,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,Z4042,Z892,Z892⟩,Z1517,(R u110 Z2374 110)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3470,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),(R Z4111 u100 100),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1653 1),Z2547⟩,⟨⟨Z528,Z3903,Z528,Z528⟩,Z1207,Z1889,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u71 Z721 71),Z3972,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1403,(R u57 Z2080 57),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3304,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z921,Z4059,Z921,Z921⟩,Z1537,(R u63 Z2394 63)⟩,⟨⟨Z421,Z3547,Z421,Z421⟩,⟨(R u70 Z1091 70),(R Z4129 u60 60),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1707,(R Z2593 u122 122)⟩,⟨⟨Z579,Z3919,Z579,Z579⟩,Z1270,(R u70 Z1938 70),Z2758⟩,⟨⟨Z760,(R Z3991 u100 100),Z760,Z760⟩,Z1419,Z2183,Z2871⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3323,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z973 u148 148),Z4077,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1566,Z2435⟩,⟨⟨Z457,Z3644,Z457,Z457⟩,⟨(R u7 Z1130 7),Z4148,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1752,Z2651⟩,⟨⟨Z622,Z3935,Z622,Z622⟩,Z1309,(R Z1979 u167 167),Z2780⟩,⟨⟨(R u1 Z798 1),Z4007,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1468,Z2262,Z2897⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3386,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1017,Z4094,Z1017,Z1017⟩,Z1614,(R u110 Z2473 110)⟩,⟨⟨Z493,Z3795,Z493,Z493⟩,Z1170,(R (R Z1823 u44 44) u164 164),Z2684⟩,⟨⟨(R u110 (R u70 Z668 70) 110),(R Z3956 u100 100),(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R Z1369 u89 89),Z2023,Z2800⟩,⟨⟨Z856,Z4025,Z856,Z856⟩,Z1492,(R (R Z2328 u105 105) u125 125),(R u123 (R u121 Z3027 121) 123)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z35,Z35⟩,⟨Z897,Z4046,Z897,Z897⟩,Z1522,(R u110 Z2379 110)⟩,⟨⟨Z368,Z3498,Z368,Z368⟩,⟨(R u6 Z1060 6),Z4116,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1659 1),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3907,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1214,(R Z1900 u69 69),Z2736⟩,⟨⟨(R u71 Z729 71),Z3976,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1407,Z2117,Z2833⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3308,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z929,Z4064,Z929,Z929⟩,(R u63 Z1541 63),(R u63 Z2401 63)⟩,⟨⟨Z433,Z3557,Z433,Z433⟩,⟨(R u70 Z1099 70),Z4134,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1724,Z2604⟩,⟨⟨Z592,Z3923,Z592,Z592⟩,Z1277,(R u110 (R u70 Z1946 70) 110),Z2762⟩,⟨⟨Z771,Z3995,Z771,Z771⟩,Z1423,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3351,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z989,Z4081,Z989,Z989⟩,(R Z1583 u127 127),(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨Z466,Z3665,Z466,Z466⟩,⟨(R u71 Z1144 71),Z4153,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1768,Z2659⟩,⟨⟨(R Z630 u69 69),Z3944,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1994 71),Z2784⟩,⟨⟨(R u1 Z808 1),Z4011,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1479 u89 89) u125 125),(R Z2271 u100 100),Z2903⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3415,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1027 u5 5),Z4098,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1627,Z2486⟩,⟨⟨Z503,Z3813,Z503,Z503⟩,Z1178,Z1853,(R Z2694 u100 100)⟩,⟨⟨(R u70 Z676 70),Z3960,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1378,Z2040,Z2804⟩,⟨⟨Z866,(R Z4029 u60 60),Z866,Z866⟩,Z1497,(R u110 Z2359 110),(R u123 (R u121 Z3040 121) 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472537 ok2472537)
